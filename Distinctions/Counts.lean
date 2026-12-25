import Distinctions.Powers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Counting bases

A question about values that join becomes a question about the numbers acting on their bases, one level down. This is `Counts` in
`cott-ledger`.

* **It is one method for `+` and for `*`** (`counted_total`): joining adds the numbers, completing takes away, and acting
  multiplies. Nothing is multiplied out.
* **By `*` nothing has to be factored** (`apart_coprime`, `apart_makes`). Taking out common divisors ends with bases that share no
  factor, and every number there was is made of them.
* **Then products of fractional powers are the same exactly when the numbers are** (`same_iff`, `method`).
* If they differ, the way the numbers lean gives the order (`leans`), or logarithms do (`order_by_logs`, `bound_tells`).
-/

namespace Distinctions

open Finset

/-! ## One level down -/

namespace OpPair

variable {S V B : Type*} [CommRing S] (P : OpPair S V)

/-- So many of each base, joined. -/
def total (base : B → V) (l : List B) (n : B → S) : V := l.foldr (fun b x => P.join (P.act (n b) (base b)) x) P.nothing

variable {P} {base : B → V} {l : List B}

theorem join_nothing (x : V) : P.join x P.nothing = x := by rw [P.join_comm, P.nothing_join]

theorem join_swap (a b c d : V) : P.join (P.join a b) (P.join c d) = P.join (P.join a c) (P.join b d) := by
  rw [P.join_assoc, P.join_assoc, ← P.join_assoc b, P.join_comm b, P.join_assoc]

theorem act_nothing (s : S) : P.act s P.nothing = P.nothing := by
  rw [← P.act_zero P.nothing, ← P.act_mul, mul_zero]

/-- Every value can be taken away again, by acting with `-1`. -/
theorem join_back (x : V) : P.join x (P.act (-1) x) = P.nothing := by
  have := P.act_add 1 (-1) x
  rwa [add_neg_cancel, P.act_zero, P.act_one, eq_comm] at this

theorem total_zero : P.total base l 0 = P.nothing := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [total, List.foldr_cons, ← total, ih, Pi.zero_apply, P.act_zero, P.nothing_join]

theorem total_add (m n : B → S) : P.total base l (m + n) = P.join (P.total base l m) (P.total base l n) := by
  induction l with
  | nil => exact (P.nothing_join _).symm
  | cons b l ih =>
    simp only [total, List.foldr_cons] at ih ⊢
    rw [ih, Pi.add_apply, P.act_add, join_swap]

theorem total_smul (s : S) (n : B → S) : P.total base l (s • n) = P.act s (P.total base l n) := by
  induction l with
  | nil => exact (act_nothing s).symm
  | cons b l ih =>
    simp only [total, List.foldr_cons] at ih ⊢
    rw [ih, P.act_join, Pi.smul_apply, smul_eq_mul, P.act_mul]

theorem total_single [DecidableEq B] {b : B} (hl : l.Nodup) (hb : b ∈ l) : P.total base l (Pi.single b 1) = base b := by
  have none : ∀ {l : List B}, b ∉ l → P.total base l (Pi.single b 1) = P.nothing := by
    intro l h
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.mem_cons, not_or] at h
      rw [total, List.foldr_cons, ← total, ih h.2, Pi.single_eq_of_ne (Ne.symm h.1), P.act_zero, P.nothing_join]
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    rw [total, List.foldr_cons, ← total]
    rw [List.nodup_cons] at hl
    by_cases h : c = b
    · subst h
      rw [none hl.1, Pi.single_eq_same, P.act_one, join_nothing]
    · rw [ih hl.2 ((List.mem_cons.1 hb).resolve_left (Ne.symm h)), Pi.single_eq_of_ne h, P.act_zero, P.nothing_join]

variable (P base l) in
/-- A value, and how many it is of each base, read off how it is written. -/
inductive Counted [DecidableEq B] : V → (B → S) → Prop
  | base {b : B} (h : b ∈ l) : Counted (base b) (Pi.single b 1)
  | nothing : Counted P.nothing 0
  /-- Joining values adds their numbers. -/
  | closed {x y : V} {m n : B → S} (hx : Counted x m) (hy : Counted y n) : Counted (P.join x y) (m + n)
  /-- Completing takes a number away. -/
  | completed {x s t : V} {m n : B → S} (ht : Counted t m) (hs : Counted s n) (h : P.join x s = t) : Counted x (m - n)
  /-- Acting multiplies the number that was there. -/
  | acted (r : S) {x : V} {n : B → S} (hx : Counted x n) : Counted (P.act r x) (r • n)

/-- **What is counted is right**, for any two related operations: a value is as many of each base as was read off. -/
theorem counted_total [DecidableEq B] (hl : l.Nodup) {x : V} {n : B → S} (h : Counted P base l x n) : x = P.total base l n := by
  induction h with
  | base h => exact (total_single hl h).symm
  | nothing => exact total_zero.symm
  | closed _ _ hx hy => rw [total_add, ← hx, ← hy]
  | @completed x s t m n _ _ h ht hs =>
    have : P.join (P.join x s) (P.act (-1) s) = x := by rw [P.join_assoc, join_back, join_nothing]
    rw [sub_eq_add_neg, total_add, ← ht, ← neg_one_smul S n, total_smul, ← hs, ← h, this]
  | acted r _ hx => rw [total_smul, ← hx]

/-- **So the question goes one level down**: the same numbers, the same value. `3 * x + 4 * x` is `7 * x` and `2^3 * 2^4` is `2^7`, both because
`3 + 4` is `7`. -/
theorem same_counts [DecidableEq B] (hl : l.Nodup) {x y : V} {m n : B → S} (hx : Counted P base l x m) (hy : Counted P base l y n)
    (h : ∀ b, m b = n b) : x = y := by
  rw [counted_total hl hx, counted_total hl hy, funext h]

/-- By `*`, so many of each base joined is a product of powers. -/
theorem total_mulPow [DecidableEq B] {base : B → Set.Ioi (0 : ℝ)} (hl : l.Nodup) (n : B → ℝ) :
    (mulPow.total base l n : ℝ) = ∏ b ∈ l.toFinset, (base b : ℝ) ^ n b := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, prod_insert (by simpa using hl.1), ← ih hl.2]
    rfl

end OpPair

/-! ## Bases that share no factor -/

namespace Counts

theorem split_smaller {n b : ℕ} (hn : 1 < n) (hb : b ≠ 0) (hg : n.gcd b ≠ 1) (ne : n ≠ b) :
    n / n.gcd b + (b / n.gcd b + n.gcd b) < n + b := by
  have g0 : 0 < n.gcd b := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨x, hx⟩ := Nat.gcd_dvd_left n b
  obtain ⟨y, hy⟩ := Nat.gcd_dvd_right n b
  generalize n.gcd b = g at *
  have ex : n / g = x := by rw [hx]; exact Nat.mul_div_cancel_left _ g0
  have ey : b / g = y := by rw [hy]; exact Nat.mul_div_cancel_left _ g0
  rw [ex, ey]
  have x0 : 0 < x := Nat.pos_of_ne_zero fun h => by simp [h] at hx; omega
  have y0 : 0 < y := Nat.pos_of_ne_zero fun h => by simp [h] at hy; omega
  have : 3 ≤ x + y := by
    by_contra h
    have h1 : x = 1 := by omega
    have h2 : y = 1 := by omega
    exact ne (by rw [hx, hy, h1, h2])
  have g2 : 2 ≤ g := by omega
  obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le g2
  rw [hx, hy]
  nlinarith

set_option linter.unusedVariables false in
/-- **Take out common divisors until there are none.** Numbers wait in the first list. One that shares a factor with a base takes
that base out, and the common part and what is left of both go back to wait. Nothing is factored. -/
def apart : List ℕ → List ℕ → List ℕ
  | [], bases => bases
  | n :: todo, bases =>
    if h1 : n ≤ 1 then apart todo bases
    else match h : bases.find? (fun b => b ≠ 0 ∧ n.gcd b ≠ 1) with
      | none => apart todo (n :: bases)
      | some b =>
        if h2 : n = b then apart todo bases
        else apart (n / n.gcd b :: b / n.gcd b :: n.gcd b :: todo) (bases.erase b)
termination_by todo bases => (todo.sum + bases.sum, todo.length)
decreasing_by
  · rw [Prod.lex_def]; simp only [List.sum_cons, List.length_cons]; omega
  · rw [Prod.lex_def]; simp only [List.sum_cons, List.length_cons]; omega
  · rw [Prod.lex_def]; simp only [List.sum_cons, List.length_cons]; omega
  · rw [Prod.lex_def]
    left
    have hb := List.find?_some h
    simp only [decide_eq_true_eq] at hb
    have := split_smaller (by omega) hb.1 hb.2 h2
    have e := (List.perm_cons_erase (List.mem_of_find?_eq_some h)).sum_eq
    simp only [List.sum_cons] at e ⊢
    omega

/-- The bases are more than `1` and no two share a factor. -/
def Apart (l : List ℕ) : Prop := (∀ b ∈ l, 1 < b) ∧ l.Pairwise Nat.Coprime

/-- **It ends with bases that share no factor.** -/
theorem apart_coprime (todo bases : List ℕ) (h : Apart bases) : Apart (apart todo bases) := by
  fun_induction apart todo bases with
  | case1 => exact h
  | case2 _ _ _ _ ih => exact ih h
  | case3 _ _ _ h1 hf ih =>
    refine ih ⟨?_, List.pairwise_cons.2 ⟨fun b hb => ?_, h.2⟩⟩
    · rintro b (_ | ⟨_, hb⟩)
      · omega
      · exact h.1 b ‹_›
    · have := List.find?_eq_none.1 hf b hb
      simp only [decide_eq_true_eq, not_and, not_not] at this
      exact this (by have := h.1 b hb; omega)
  | case4 _ _ _ _ _ ih => exact ih h
  | case5 n todo bases h1 b hf h2 ih =>
    exact ih ⟨fun c hc => h.1 c (List.mem_of_mem_erase hc), h.2.sublist List.erase_sublist⟩

/-- A product of numbers from the list, each as often as wanted. -/
def Makes (l : List ℕ) (m : ℕ) : Prop := m ∈ Submonoid.closure {b | b ∈ l}

/-- **Every number there was is made of the bases it ends with.** -/
theorem apart_makes (todo bases : List ℕ) : (∀ m ∈ todo, 0 < m → Makes (apart todo bases) m) ∧
    ∀ m ∈ bases, 0 < m → Makes (apart todo bases) m := by
  fun_induction apart todo bases with
  | case1 bases => exact ⟨by simp, fun m hm _ => Submonoid.subset_closure hm⟩
  | case2 _ _ _ h1 ih =>
    refine ⟨fun m hm h0 => ?_, ih.2⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain rfl : m = 1 := by omega
      exact one_mem _
    · exact ih.1 m hm h0
  | case3 _ _ _ h1 hf ih =>
    refine ⟨fun m hm h0 => ?_, fun m hm h0 => ih.2 m (List.mem_cons_of_mem _ hm) h0⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ih.2 m List.mem_cons_self h0
    · exact ih.1 m hm h0
  | case4 _ _ _ h1 hf ih =>
    refine ⟨fun m hm h0 => ?_, ih.2⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ih.2 m (List.mem_of_find?_eq_some hf) h0
    · exact ih.1 m hm h0
  | case5 n todo bases h1 b hf h2 ih =>
    have hb := List.find?_some hf
    simp only [decide_eq_true_eq] at hb
    have g0 : 0 < n.gcd b := Nat.gcd_pos_of_pos_left _ (by omega)
    have made : ∀ c, 0 < c → c / n.gcd b ∈ [n / n.gcd b, b / n.gcd b] → n.gcd b ∣ c → Makes (apart (n / n.gcd b :: b / n.gcd b :: n.gcd b :: todo) (bases.erase b)) c := by
      intro c c0 hc hd
      rw [← Nat.mul_div_cancel' hd]
      refine mul_mem (ih.1 _ (by simp) g0) (ih.1 _ ?_ (Nat.div_pos (Nat.le_of_dvd c0 hd) g0))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      tauto
    refine ⟨fun m hm h0 => ?_, fun m hm h0 => ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact made m h0 (by simp) (Nat.gcd_dvd_left _ _)
      · exact ih.1 m (by simp [hm]) h0
    · by_cases e : m = b
      · subst e
        exact made m h0 (by simp) (Nat.gcd_dvd_right _ _)
      · exact ih.2 m ((List.mem_erase_of_ne e).2 hm) h0

/-- What is made of the bases is a product of powers of them. -/
theorem Makes.powers {l : List ℕ} {m : ℕ} (h : Makes l m) : ∃ k : ℕ → ℕ, m = ∏ b ∈ l.toFinset, b ^ k b := by
  induction h using Submonoid.closure_induction with
  | mem b hb =>
    refine ⟨Pi.single b 1, ?_⟩
    rw [prod_eq_single_of_mem b (List.mem_toFinset.2 hb) fun c _ hc => by rw [Pi.single_eq_of_ne hc, pow_zero]]
    simp
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨k, rfl⟩ := hy
    exact ⟨j + k, by simp [pow_add, prod_mul_distrib]⟩

/-! ## The same exactly when the numbers are -/

/-- Whole numbers above `1`, no two with a factor in common. -/
structure Bases (B : Finset ℕ) : Prop where
  big : ∀ b ∈ B, 1 < b
  coprime : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → a.Coprime b

theorem Apart.bases {l : List ℕ} (h : Apart l) : Bases l.toFinset where
  big b hb := h.1 b (List.mem_toFinset.1 hb)
  coprime _ ha _ hb ne :=
    have : Std.Symm Nat.Coprime := ⟨fun _ _ h => h.symm⟩
    h.2.forall (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) ne

variable {B : Finset ℕ}

/-- How often a base divides is how many of it there are, so the numbers can be read off by dividing. -/
theorem counted_by_dividing (hB : Bases B) (k : ℕ → ℕ) {b : ℕ} (hb : b ∈ B) (j : ℕ) : b ^ j ∣ ∏ c ∈ B, c ^ k c ↔ j ≤ k b := by
  rw [← mul_prod_erase B _ hb]
  have co : (b ^ j).Coprime (∏ c ∈ B.erase b, c ^ k c) :=
    Nat.coprime_prod_right_iff.2 fun c hc => (hB.coprime b hb c (mem_of_mem_erase hc) (ne_of_mem_erase hc).symm).pow _ _
  rw [co.dvd_mul_right, Nat.pow_dvd_pow_iff_le_right (hB.big b hb)]

theorem whole_le (hB : Bases B) {z : ℕ → ℤ} (h : ∏ b ∈ B, (b : ℝ) ^ z b = 1) {b : ℕ} (hb : b ∈ B) : z b ≤ 0 := by
  by_contra hz
  push Not at hz
  have pos : ∀ c ∈ B, (c : ℝ) ≠ 0 := fun c hc => by have := hB.big c hc; positivity
  have e : ∏ c ∈ B, c ^ (z c).toNat = ∏ c ∈ B, c ^ (-z c).toNat := by
    have : ∏ c ∈ B, (c : ℝ) ^ (z c).toNat = ∏ c ∈ B, (c : ℝ) ^ (-z c).toNat := by
      rw [← mul_one (∏ c ∈ B, (c : ℝ) ^ (-z c).toNat), ← h, ← prod_mul_distrib]
      refine prod_congr rfl fun c hc => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (pos c hc)]
      congr 1
      omega
    exact_mod_cast this
  have d : b ∣ ∏ c ∈ B, c ^ (-z c).toNat := by
    rw [← e]
    exact (dvd_pow_self b (by omega)).trans (dvd_prod_of_mem _ hb)
  have co : b.Coprime (∏ c ∈ B, c ^ (-z c).toNat) := by
    refine Nat.coprime_prod_right_iff.2 fun c hc => ?_
    by_cases hc' : c = b
    · subst hc'
      rw [show (-z c).toNat = 0 by omega, pow_zero]
      exact Nat.coprime_one_right c
    · exact (hB.coprime b hb c hc (Ne.symm hc')).pow_right _
  have := Nat.Coprime.eq_one_of_dvd co d
  have := hB.big b hb
  omega

/-- **No product of fractional powers of such bases is `1`**, but for none of each. -/
theorem none_of_each (hB : Bases B) (r : ℕ → ℚ) : ∏ b ∈ B, (b : ℝ) ^ (r b : ℝ) = 1 ↔ ∀ b ∈ B, r b = 0 := by
  constructor
  · intro h
    set D := ∏ b ∈ B, (r b).den with hD
    have D0 : D ≠ 0 := prod_ne_zero_iff.2 fun b _ => (r b).den_nz
    have hz : ∀ b, ∃ z : ℤ, b ∈ B → r b * D = z := by
      intro b
      by_cases hb : b ∈ B
      · obtain ⟨d, hd⟩ := dvd_prod_of_mem (fun b => (r b).den) hb
        refine ⟨(r b).num * d, fun _ => ?_⟩
        rw [hD, hd]
        push_cast
        rw [← mul_assoc, Rat.mul_den_eq_num]
      · exact ⟨0, fun h => absurd h hb⟩
    choose z hz using hz
    have h' : ∏ b ∈ B, (b : ℝ) ^ z b = 1 := by
      calc ∏ b ∈ B, (b : ℝ) ^ z b = ∏ b ∈ B, ((b : ℝ) ^ (r b : ℝ)) ^ D := by
            refine prod_congr rfl fun b hb => ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_intCast]
            congr 1
            exact_mod_cast (hz b hb).symm
        _ = 1 := by rw [prod_pow, h, one_pow]
    have hn : ∏ b ∈ B, (b : ℝ) ^ (-z) b = 1 := by simp [h']
    intro b hb
    have h1 := whole_le hB h' hb
    have h2 := whole_le hB hn hb
    rw [Pi.neg_apply] at h2
    have h3 : z b = 0 := by omega
    have := hz b hb
    rw [h3, Int.cast_zero, mul_eq_zero] at this
    exact this.resolve_right (by exact_mod_cast D0)
  · intro h
    exact prod_eq_one fun b hb => by rw [h b hb]; simp

theorem ratio (hB : ∀ b ∈ B, 0 < b) (r s : ℕ → ℝ) :
    (∏ b ∈ B, (b : ℝ) ^ r b) / ∏ b ∈ B, (b : ℝ) ^ s b = ∏ b ∈ B, (b : ℝ) ^ (r b - s b) := by
  rw [← prod_div_distrib]
  exact prod_congr rfl fun b hb => (Real.rpow_sub (by exact_mod_cast hB b hb) _ _).symm

theorem powers_pos (hB : ∀ b ∈ B, 0 < b) (r : ℕ → ℝ) : 0 < ∏ b ∈ B, (b : ℝ) ^ r b :=
  prod_pos fun b hb => Real.rpow_pos_of_pos (by exact_mod_cast hB b hb) _

/-- **Two products of fractional powers are the same exactly when they are as many of each base.** -/
theorem same_iff (hB : Bases B) (r s : ℕ → ℚ) :
    ∏ b ∈ B, (b : ℝ) ^ (r b : ℝ) = ∏ b ∈ B, (b : ℝ) ^ (s b : ℝ) ↔ ∀ b ∈ B, r b = s b := by
  have h0 : ∀ b ∈ B, 0 < b := fun b hb => by have := hB.big b hb; omega
  rw [← div_eq_one_iff_eq (powers_pos h0 _).ne', ratio h0]
  have := none_of_each hB (r - s)
  simp only [Pi.sub_apply, Rat.cast_sub, sub_eq_zero] at this
  exact this

/-- **The whole method.** Take any positive whole numbers, each to a fractional power, so that roots and quotients are included. Take out common divisors, and
add up how many there are of each base that is left. The product is `1` exactly when every one of those numbers is `0`. -/
theorem method (l : List ℕ) (hl : ∀ m ∈ l, 0 < m) : ∃ k : ℕ → ℕ → ℕ, (∀ m ∈ l, m = ∏ b ∈ (apart l []).toFinset, b ^ k m b) ∧
    ∀ r : ℕ → ℚ, ∏ m ∈ l.toFinset, (m : ℝ) ^ (r m : ℝ) = 1 ↔
      ∀ b ∈ (apart l []).toFinset, ∑ m ∈ l.toFinset, r m * k m b = 0 := by
  have hB := (apart_coprime l [] ⟨by simp, List.Pairwise.nil⟩).bases
  have hk : ∀ m, ∃ k : ℕ → ℕ, m ∈ l → m = ∏ b ∈ (apart l []).toFinset, b ^ k b := by
    intro m
    by_cases hm : m ∈ l
    · obtain ⟨k, hk⟩ := ((apart_makes l []).1 m hm (hl m hm)).powers
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose k hk using hk
  refine ⟨k, hk, fun r => ?_⟩
  rw [← none_of_each hB]
  have : ∏ m ∈ l.toFinset, (m : ℝ) ^ (r m : ℝ) =
      ∏ b ∈ (apart l []).toFinset, (b : ℝ) ^ ((∑ m ∈ l.toFinset, r m * k m b : ℚ) : ℝ) := by
    calc ∏ m ∈ l.toFinset, (m : ℝ) ^ (r m : ℝ)
        = ∏ m ∈ l.toFinset, ∏ b ∈ (apart l []).toFinset, (b : ℝ) ^ ((r m : ℝ) * k m b) := by
          refine prod_congr rfl fun m hm => ?_
          have e : (m : ℝ) = ∏ b ∈ (apart l []).toFinset, (b : ℝ) ^ k m b := by exact_mod_cast hk m (List.mem_toFinset.1 hm)
          conv_lhs => rw [e]
          rw [← Real.finsetProd_rpow _ _ fun b _ => by positivity]
          refine prod_congr rfl fun b _ => ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
      _ = _ := by
          rw [prod_comm]
          refine prod_congr rfl fun b hb => ?_
          have b0 : (0 : ℝ) < b := by have := hB.big b hb; positivity
          push_cast
          rw [Real.rpow_sum_of_pos b0]
  rw [this]

/-! ## Which is greater -/

/-- **If all the numbers lean one way, so do the values.** The bases can be any positive values and the numbers any reals. A base above
`1` leans with its number and one below `1` against it. -/
theorem leans {C : Type*} {T : Finset C} {base n : C → ℝ} (h0 : ∀ c ∈ T, 0 < base c)
    (h : ∀ c ∈ T, 0 ≤ n c * Real.log (base c)) {c : C} (hc : c ∈ T) (hs : 0 < n c * Real.log (base c)) : 1 < ∏ c ∈ T, base c ^ n c := by
  have e : ∏ c ∈ T, base c ^ n c = Real.exp (∑ c ∈ T, n c * Real.log (base c)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun c hc => by rw [Real.rpow_def_of_pos (h0 c hc), mul_comm]
  rw [e, Real.one_lt_exp_iff]
  exact sum_pos' h ⟨c, hc, hs⟩

/-- **Otherwise logarithms give the order**: it is the side of `0` that one sum is on. -/
theorem order_by_logs (hB : ∀ b ∈ B, 0 < b) (r s : ℕ → ℝ) :
    ∏ b ∈ B, (b : ℝ) ^ r b < ∏ b ∈ B, (b : ℝ) ^ s b ↔ ∑ b ∈ B, (r b - s b) * Real.log b < 0 := by
  rw [← div_lt_one (powers_pos hB _), ratio hB, ← Real.log_neg_iff (powers_pos hB _), Real.log_prod]
  · refine Eq.to_iff (congrArg (· < 0) (sum_congr rfl fun b hb => ?_))
    exact Real.log_rpow (by exact_mod_cast hB b hb) _
  · exact fun b hb => (Real.rpow_pos_of_pos (by exact_mod_cast hB b hb) _).ne'

/-- **That sum is not `0` when the numbers are fractions that differ**, so looking closely enough always tells. -/
theorem logs_ne_zero (hB : Bases B) {r s : ℕ → ℚ} {b : ℕ} (hb : b ∈ B) (h : r b ≠ s b) :
    ∑ b ∈ B, ((r b : ℝ) - s b) * Real.log b ≠ 0 := by
  have h0 : ∀ b ∈ B, 0 < b := fun b hb => by have := hB.big b hb; omega
  intro hz
  refine h ((same_iff hB r s).1 (le_antisymm ?_ ?_) b hb)
  · refine not_lt.1 fun hl => ?_
    rw [order_by_logs h0] at hl
    have : ∑ b ∈ B, ((s b : ℝ) - r b) * Real.log b = -∑ b ∈ B, ((r b : ℝ) - s b) * Real.log b := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this, hz] at hl
    simp at hl
  · refine not_lt.1 fun hl => ?_
    rw [order_by_logs h0, hz] at hl
    exact lt_irrefl _ hl

/-- A value known up to an error smaller than itself is on the side it seems to be. -/
theorem bound_tells {x v e : ℝ} (h : |v - x| ≤ e) (hv : e < |v|) : (0 < v ↔ 0 < x) ∧ (v < 0 ↔ x < 0) := by
  rw [abs_le] at h
  rcases lt_abs.1 hv with hv | hv <;> refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_, fun _ => ?_⟩ <;> linarith

/-- And **every value but `0` is told by some error**: any bound smaller than half of it will do. -/
theorem bound_enough {x v e : ℝ} (h : |v - x| ≤ e) (he : 2 * e < |x|) : e < |v| := by
  have := abs_sub_abs_le_abs_sub x v
  rw [abs_sub_comm] at this
  linarith

end Counts

end Distinctions
