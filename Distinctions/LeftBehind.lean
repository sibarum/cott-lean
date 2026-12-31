import Distinctions.Decay

/-!
# What a loop leaves behind when it closes

`Decay.lean` and `TwoRoutes.lean` take a `−1` between two routes as given. Here is what closing a loop leaves there, for ports that hold real numbers. A loop closes in one of four ways, and each acts as a link: the same value, the
mirror, the crossed mirror, or the opposite (`way`).

**A closing does not leave a `−1`.** The sign of one link is not a fact: a link and minus that link say the same (`sign_free`).

**It leaves one of three kinds, or nothing**, and the `−1` is between two of them.

* **Taking one kind round another gives `−1`**, exactly when both are there and they differ (`round_other`, `minus_iff`). No choice of signs or sizes changes that (`round_free`). It was not put in.
* **Two alike are nothing, and two that differ are the third** (`combine`).
* **So something of one kind that can pass another on either side has two routes that cancel** (`routes_cancel`).

**They never come alone.** Join ports in a ring, and let all but the last have closed in some way. The last can then close in one way only, with certainty (`last_forced`), and all of them together are nothing (`none_left`). If the
others left nothing, neither does the last (`never_alone`). A turn in the ring is the exception: then something can be left over, with the odds below.

**How often:** two ports that were not connected leave each of the four a quarter of the time (`FourWays.quarter`), and a loop with a turn by `θ` in it leaves the opposite with `sin² θ` (`ClosingOdds.turn_closes`).

In physics these are known: they are the outcomes of entanglement swapping, and they multiply as the particles of the toric code do. Not shown: where they are, what they cost, and that they move. A pair that is carried round one of them alone
comes back changed, so they are not defects of the kind that can count as a particle in `AlgebraicPhysics/Defects.lean`, where the pair comes back as itself or as minus itself.
-/

namespace Distinctions.LeftBehind

open Matrix Real Distinctions.Chains Distinctions.TwoAnswers Distinctions.ClosedLoops Distinctions.ClosingOdds

/-- The kinds. `0` is nothing. The first entry says whether the mirror is in it, the second whether the crossed mirror is. -/
abbrev Kind := ZMod 2 × ZMod 2

/-- The link that a closing acts as: the same, the crossed mirror, the mirror, and the opposite. -/
def way (p : Kind) : Matrix (Fin 2) (Fin 2) ℝ := match p with
  | (0, 0) => !![1, 0; 0, 1]
  | (0, 1) => !![0, 1; 1, 0]
  | (1, 0) => !![1, 0; 0, -1]
  | (1, 1) => !![0, 1; -1, 0]

/-- What the record and the light answer when a loop closes that way. -/
def saysY (p : Kind) : Fin 2 → ℝ := match p with
  | (0, 0) => ![1, 0]
  | (0, 1) => ![0, 1]
  | (1, 0) => ![1, 0]
  | (1, 1) => ![0, 1]
def saysZ (p : Kind) : Fin 2 → ℝ := match p with
  | (0, 0) => ![1, 1]
  | (0, 1) => ![1, 1]
  | (1, 0) => ![-1, 1]
  | (1, 1) => ![-1, 1]

/-- What a closing of that kind reads of the numbers at the two ports. -/
def reads (M : Matrix (Fin 2) (Fin 2) ℝ) (p : Kind) : ℝ := match p with
  | (0, 0) => M 0 0 + M 1 1
  | (0, 1) => M 0 1 + M 1 0
  | (1, 0) => M 0 0 - M 1 1
  | (1, 1) => M 0 1 - M 1 0

theorem kinds (P : Kind → Prop) (a : P (0, 0)) (b : P (0, 1)) (c : P (1, 0)) (d : P (1, 1)) (p : Kind) : P p := by
  obtain ⟨x, y⟩ := p
  fin_cases x <;> fin_cases y <;> assumption

/-- **The sign of a link is not a fact**, and neither is its size. -/
theorem sign_free (C : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ} (hc : c ≠ 0) (x v : Fin 2 → ℝ) : at2 (c • C) x v = 0 ↔ at2 C x v = 0 := by
  have : at2 (c • C) x v = c * at2 C x v := by simp [at2]; ring
  rw [this, mul_eq_zero, or_iff_right hc]

/-! ## One round another -/

/-- What taking one kind round another gives. -/
def sgn (p q : Kind) : ℝ := if p.1 * q.2 + p.2 * q.1 = 0 then 1 else -1

/-- **Taking one kind round another gives a sign.** -/
theorem round_other (p q : Kind) : way p * way q = sgn p q • (way q * way p) := by
  refine kinds (fun p => way p * way q = sgn p q • (way q * way p)) ?_ ?_ ?_ ?_ p <;>
    refine kinds (fun q => way _ * way q = sgn _ q • (way q * way _)) ?_ ?_ ?_ ?_ q <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [way, sgn, Matrix.mul_apply, Fin.sum_univ_two, show (1 : ZMod 2) + 1 = 0 from rfl])

/-- **It is `−1` exactly when both are there and they differ.** -/
theorem minus_iff (p q : Kind) : sgn p q = -1 ↔ p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q := by
  have h : (p.1 * q.2 + p.2 * q.1 = 0) ↔ ¬ (p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q) := by revert p q; decide
  unfold sgn
  by_cases c : p.1 * q.2 + p.2 * q.1 = 0
  · rw [if_pos c]; constructor
    · intro e; norm_num at e
    · exact fun e => absurd e (h.1 c)
  · rw [if_neg c]; exact ⟨fun _ => not_not.1 fun e => c (h.2 e), fun _ => rfl⟩

/-- **No choice of sign or size for the links changes it.** -/
theorem round_free (p q : Kind) (c d : ℝ) : (c • way p) * (d • way q) = sgn p q • ((d • way q) * (c • way p)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, round_other, smul_comm, mul_comm d c]

/-- **Two alike are nothing, and two that differ are the third**, up to a sign. -/
theorem combine (p q : Kind) : way p * way q = way (p + q) ∨ way p * way q = -way (p + q) := by
  refine kinds (fun p => way p * way q = way (p + q) ∨ way p * way q = -way (p + q)) ?_ ?_ ?_ ?_ p <;>
    refine kinds (fun q => way _ * way q = way (_ + q) ∨ way _ * way q = -way (_ + q)) ?_ ?_ ?_ ?_ q <;>
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;> simp [way, Matrix.mul_apply, Fin.sum_univ_two, show (1 : ZMod 2) + 1 = 0 from rfl]; done)
    | (right; ext i j; fin_cases i <;> fin_cases j <;> simp [way, Matrix.mul_apply, Fin.sum_univ_two, show (1 : ZMod 2) + 1 = 0 from rfl]; done)

/-- **Past another kind on the one side or on the other: the two routes cancel.** -/
theorem routes_cancel {p q : Kind} (hp : p ≠ 0) (hq : q ≠ 0) (h : p ≠ q) : way p * way q + way q * way p = 0 := by
  rw [round_other, (minus_iff p q).2 ⟨hp, hq, h⟩, neg_one_smul, neg_add_cancel]

/-- Otherwise they are the same route twice. -/
theorem routes_add {p q : Kind} (h : p = 0 ∨ q = 0 ∨ p = q) : way p * way q + way q * way p = (2 : ℝ) • (way q * way p) := by
  have : sgn p q = 1 := by
    have m : ¬ sgn p q = -1 := fun e => by
      obtain ⟨a, b, c⟩ := (minus_iff p q).1 e
      rcases h with h | h | h
      · exact a h
      · exact b h
      · exact c h
    unfold sgn at m ⊢
    split_ifs at m ⊢
    · rfl
    · exact absurd rfl m
  rw [round_other, this, one_smul, two_smul]

/-! ## A ring -/

/-- What a row of closings comes to. -/
theorem row (l : List Kind) : (l.map way).prod = way l.sum ∨ (l.map way).prod = -way l.sum := by
  induction l with
  | nil => left; ext i j; fin_cases i <;> fin_cases j <;> simp [way]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    rcases ih with e | e <;> rw [e] <;> rcases combine p l.sum with c | c
    · exact .inl c
    · exact .inr c
    · right; rw [mul_neg, c]
    · left; rw [mul_neg, c, neg_neg]

section
variable {D : ((Fin 2 → ℝ) → Prop) → (Fin 2 → ℝ) → ℝ} {A : (Fin 2 → ℝ) → ℝ} (O : Odds D A) (H : Asks D A)
include O H

omit O H in
/-- What a closing of kind `k` reads of `M`. -/
theorem read_way (s k : Kind) : reads (way s) k ^ 2 = if k = s then 4 else 0 := by
  revert k
  refine kinds (fun s => ∀ k, reads (way s) k ^ 2 = if k = s then 4 else 0) ?_ ?_ ?_ ?_ s <;>
    refine kinds (fun k => reads (way _) k ^ 2 = if k = _ then 4 else 0) ?_ ?_ ?_ ?_ <;> norm_num [reads, way]

omit O H in
theorem way_size (s : Kind) : size (way s) = 2 :=
  kinds (fun s => size (way s) = 2) (by norm_num [size, way]) (by norm_num [size, way]) (by norm_num [size, way]) (by norm_num [size, way]) s

theorem way_closes {J α β} (s : Kind) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M = way s ∨ M = -way s) (Q : TwoAsked D (Joined M) J α β) (k : Kind) :
    J (saysY k) (saysZ k) = if k = s then 1 else 0 := by
  obtain ⟨a, b, c, d⟩ := closing O H Q
  have e : J (saysY k) (saysZ k) * (2 * size M) = reads M k ^ 2 := kinds (fun k => J (saysY k) (saysZ k) * (2 * size M) = reads M k ^ 2) a c b d k
  have two : size M = 2 := by
    rcases hM with rfl | rfl
    · exact way_size s
    · rw [← way_size s]; simp [size]
  have r : reads M k ^ 2 = reads (way s) k ^ 2 := by
    rcases hM with rfl | rfl
    · rfl
    · have : reads (-way s) k = -reads (way s) k := kinds (fun k => reads (-way s) k = -reads (way s) k) (by simp [reads]; ring) (by simp [reads]; ring) (by simp [reads]; ring) (by simp [reads]; ring) k
      rw [this, neg_sq]
  rw [two, r, read_way] at e
  split_ifs at e ⊢ <;> linarith

/-- **The last closing in a ring has no choice.** `l` are the ways in which the others closed. -/
theorem last_forced {J α β} (l : List Kind) (Q : TwoAsked D (Joined (l.map way).prod) J α β) (k : Kind) : J (saysY k) (saysZ k) = if k = l.sum then 1 else 0 :=
  way_closes O H l.sum (row l) Q k

/-- **All of them together are nothing.** -/
theorem none_left {J α β} (l : List Kind) (Q : TwoAsked D (Joined (l.map way).prod) J α β) {k : Kind} (h : J (saysY k) (saysZ k) ≠ 0) : l.sum + k = 0 := by
  rw [last_forced O H l Q] at h
  have e : k = l.sum := by by_contra n; exact h (if_neg n)
  rw [e]
  have : ∀ s : Kind, s + s = 0 := by decide
  exact this _

/-- **One is never left alone**: if the others left nothing, neither does the last. -/
theorem never_alone {J α β} (l : List Kind) (z : ∀ p ∈ l, p = 0) (Q : TwoAsked D (Joined (l.map way).prod) J α β) {k : Kind} (hk : k ≠ 0) : J (saysY k) (saysZ k) = 0 := by
  rw [last_forced O H l Q, List.sum_eq_zero z, if_neg hk]
end

end Distinctions.LeftBehind
