import Distinctions.Ledger
import Distinctions.Memory

/-!
# Reading the ledger with memories

Every line comes to a memory: a value, and what cancelled on the way. This is `Residues` in `cott-ledger`. `t - s` is read as
`t + (-s)`, so that the cancelling is carried out. `Residues` also counts ones, which is in `Ones.lean` and not here: what is said to be the
same here has the same amounts there, and `x * 0` has a one that `x - x` has not.

* **The values are the ordinary ones** (`fits_value`): where nothing has zeros below, the values alone fit every line, as the
  ledger reads them.
* **`x - x` keeps the value of `x`** on one zero, whatever `x` remembers (`less_itself`), and `0 - 0` is `0` (`zero_less_zero`). So for values
  that are not `0`, `x - x` and `y - y` are the same only if `x` and `y` have one value (`less_itself_tells`).
* **A typed `0` is one zero**, `0 ^ 1`, as `1` is `0 ^ 0` (`zero_pow_eq`). So `0 + 0` is `2 * 0` (`zero_add_zero`), `x * 0` is `x - x`
  (`times_zero`), and multiplying by any typed number can be undone (`times_typed_undo`).
* Read as "what and `x` make `x`", it would be a bare `0` and keep nothing (`completion_forgets`).

Opened pairs are not read: what the root of a memory is, is not known.
-/

namespace Distinctions.LedgerMemory

open Ledger Memory

variable {I K : Type*} [Field K]

/-- A whole number as typed. `0` is one zero, and the others remember nothing. -/
noncomputable def typed (n : ℤ) : Mem K := if n = 0 then on 1 1 else num (n : K)

/-- Whether the memory `x` fits an entry, when the other lines have the memories `m`. -/
def Remembers (m : I → Mem K) (x : Mem K) : Entry I → Prop
  | .blank => True
  | .whole n => x = typed n
  | .closed .split l r => x = close (m l) (m r)
  | .closed .polarize l r => x = m l * m r
  | .completed .split t s => x = close (m t) (-m s)
  | .completed .polarize t s => x * m s = m t
  | .acted .split n y => x = m n * m y
  | .acted .polarize n y => ∃ k : ℕ, (m n = typed k ∧ x = m y ^ k) ∨ (m n = typed (-k) ∧ x * m y ^ k = 1)
  | .opened _ _ _ => False
  | .defined d => x = m d

/-- Nothing has zeros below it. -/
def NoneBelow (p : Mem K) : Prop := ∀ n : ℤ, n < 0 → p.coeff n = 0

theorem NoneBelow.series {p : Mem K} (h : NoneBelow p) : ∃ r : PowerSeries K, (r : Mem K) = p := by
  refine ⟨PowerSeries.mk fun n => p.coeff n, ?_⟩
  ext n
  rw [PowerSeries.coeff_coe]
  split_ifs with hn
  · exact (h n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]

theorem value_series (r : PowerSeries K) : (r : Mem K).coeff 0 = PowerSeries.constantCoeff r := by
  simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) r 0

theorem value_mul {p q : Mem K} (hp : NoneBelow p) (hq : NoneBelow q) : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  obtain ⟨r, rfl⟩ := hp.series
  obtain ⟨s, rfl⟩ := hq.series
  exact mul_value r s

theorem value_mul_pow {p q : Mem K} (hp : NoneBelow p) (hq : NoneBelow q) (k : ℕ) :
    (p * q ^ k).coeff 0 = p.coeff 0 * q.coeff 0 ^ k := by
  obtain ⟨r, rfl⟩ := hp.series
  obtain ⟨s, rfl⟩ := hq.series
  rw [← map_pow, ← map_mul, value_series, value_series, value_series, map_mul, map_pow]

theorem value_num (x : K) : (num x).coeff 0 = x := by simp [num]

theorem value_typed (n : ℤ) : (typed n : Mem K).coeff 0 = n := by
  unfold typed
  split_ifs with h
  · simp [on, h]
  · exact value_num _

theorem value_one : (1 : Mem K).coeff 0 = 1 := by simp

/-- **The values are the ordinary ones.** If memories fit the lines, and none has zeros below, their values fit them too. -/
theorem fits_value {e : Book I} {S : Set I} {m : I → Mem K} (closed : ∀ i ∈ S, ∀ j ∈ (e i).mentions, j ∈ S)
    (fits : ∀ i ∈ S, Remembers m (m i) (e i)) (none : ∀ i ∈ S, NoneBelow (m i)) : Fits e S fun i => (m i).coeff 0 := by
  intro i hi
  have h := fits i hi
  have hm := fun j hj => none j (closed i hi j hj)
  have hx := none i hi
  revert h hm
  rcases e i with _ | n | ⟨_ | _, l, r⟩ | ⟨_ | _, t, s⟩ | ⟨_ | _, n, y⟩ | ⟨s, p, y⟩ | d <;>
    simp only [Remembers, Entry.Holds, Entry.mentions] <;> intro h hm
  · trivial
  · rw [h, value_typed]
  · rw [h, close_value]
  · rw [h, value_mul (hm l (by simp)) (hm r (by simp))]
  · rw [h, close_value, HahnSeries.coeff_neg]; ring
  · rw [← h, value_mul hx (hm s (by simp))]
  · rw [h, value_mul (hm n (by simp)) (hm y (by simp))]
  · obtain ⟨k, ⟨hn, h⟩ | ⟨hn, h⟩⟩ := h
    · refine ⟨k, .inl ⟨by rw [hn, value_typed]; simp, ?_⟩⟩
      have one : NoneBelow (1 : Mem K) := fun j hj => by simp [HahnSeries.coeff_one, hj.ne]
      have := value_mul_pow one (hm y (by simp)) k
      rwa [one_mul, value_one, one_mul, ← h] at this
    · refine ⟨k, .inr ⟨by rw [hn, value_typed]; simp, ?_⟩⟩
      rw [← value_mul_pow hx (hm y (by simp)), h, value_one]
  · exact h.elim
  · rw [h]

/-! ### `0` is one zero

`on n 1` is `0 ^ n`, so `1` is `0 ^ 0` and a typed `0` is `0 ^ 1`. -/

theorem typed_zero : (typed 0 : Mem K) = on 1 1 := if_pos rfl

/-- **Powers of `0` count up from `1`.** -/
theorem zero_pow_eq (n : ℕ) : (typed 0 : Mem K) ^ n = on n 1 := by
  induction n with
  | zero => simp [on]
  | succ n ih => rw [pow_succ, ih, typed_zero, on_mul, one_mul, Nat.cast_succ]

/-- `1 - 1` is `0`, as typed. -/
theorem one_less_one : close (num (1 : K)) (num (-1)) = typed 0 := by rw [erase, typed_zero]

/-- **`x * 0` is `x - x`**, and both keep `x`. -/
theorem times_zero (x : K) : num x * typed 0 = close (num x) (num (-x)) := by
  rw [erase, typed_zero, num, ← on, on_mul, zero_add, mul_one]

/-- **`0 + 0` is `2 * 0`**, where `2` is not `0`. -/
theorem zero_add_zero (h : (2 : K) ≠ 0) : close (typed 0) (typed 0) = num (2 : K) * typed 0 := by
  rw [times_zero, erase, typed_zero, close_plain, on_add, one_add_one_eq_two]
  intro n hn
  by_cases h1 : (n : ℤ) = 1
  · rw [h1] at hn; simp [on, one_add_one_eq_two, h] at hn
  · simp [on, h1]

/-- Nothing typed is a bare `0`, where whole numbers are not `0` unless typed so. -/
theorem typed_ne_nothing [CharZero K] (n : ℤ) : (typed n : Mem K) ≠ 0 := by
  unfold typed
  split_ifs with h
  · exact on_ne_zero 1 one_ne_zero
  · exact on_ne_zero 0 (Int.cast_ne_zero.2 h)

/-- **Multiplying by any typed number can be undone**, by `0` too. -/
theorem times_typed_undo [CharZero K] {p p' : Mem K} (n : ℤ) (h : p * typed n = p' * typed n) : p = p' :=
  mul_undo (typed_ne_nothing n) h

/-- And `1` is still not `2`: `0` and `2 * 0` have one value, and are not the same. -/
theorem zero_ne_two_zeros : (typed 0 : Mem K) ≠ num (2 : K) * typed 0 := by
  rw [times_zero, erase, typed_zero]
  intro h
  have := congrArg (·.coeff 1) h
  simp only [on, HahnSeries.coeff_single_same] at this
  exact one_ne_zero (α := K) (by linear_combination -this)

open scoped Classical in
/-- **`x - x` keeps the value of `x`** on one zero, whatever else `x` remembers. If the value is `0`, its zeros stay. -/
theorem less_itself {e : Book I} {m : I → Mem K} {i x : I} (h : e i = .completed .split x x) (hm : Remembers m (m i) (e i)) :
    (m i).coeff 0 = 0 ∧ (m i).coeff 1 = if (m x).coeff 0 = 0 then (m x).coeff 1 else (m x).coeff 0 := by
  rw [h] at hm
  simp only [Remembers] at hm
  constructor
  · rw [hm, close_value, HahnSeries.coeff_neg, add_neg_cancel]
  · have := close_coeff (m x) (-m x) 1
    rw [Nat.cast_one] at this
    rw [hm, this]
    by_cases h0 : (m x).coeff 0 = 0 <;> by_cases h1 : (m x).coeff 1 = 0 <;> simp [carry, up, keep, h0, h1]

/-- So what was taken from itself can be told from what is left, if it was not `0`. -/
theorem less_itself_tells {e : Book I} {m : I → Mem K} {i j x y : I} (hi : e i = .completed .split x x)
    (hj : e j = .completed .split y y) (mi : Remembers m (m i) (e i)) (mj : Remembers m (m j) (e j)) (same : m i = m j)
    (hx : (m x).coeff 0 ≠ 0) (hy : (m y).coeff 0 ≠ 0) : (m x).coeff 0 = (m y).coeff 0 := by
  have h1 := (less_itself hi mi).2
  have h2 := (less_itself hj mj).2
  rw [if_neg hx] at h1
  rw [if_neg hy] at h2
  rw [← h1, ← h2, same]

/-- **`0 - 0` is `0`**, as typed. -/
theorem zero_less_zero : close (typed 0) (-typed 0) = (typed 0 : Mem K) := by
  have : -(typed 0 : Mem K) = on ((0 : ℕ) + 1) (-1) := by simp [typed_zero, on]
  rw [this, show (typed 0 : Mem K) = on ((0 : ℕ) + 1) 1 by simp [typed_zero], zeros_stay]

/-- **Read as a completion it forgets**: only a bare `0` and `x` make `x`. -/
theorem completion_forgets [CharZero K] (p x : Mem K) : close p x = x ↔ p = 0 := by
  constructor
  · intro h
    have h0 : p.coeff 0 = 0 := by
      have := congrArg (·.coeff 0) h
      simp only [close_value] at this
      linear_combination this
    have hu (n : ℕ) : up (fun n => p.coeff n) (fun n => x.coeff n) n = 0 := by
      unfold up
      split_ifs with e
      · have := e.2
        simp only [Nat.cast_zero, h0, zero_add] at this
        simp [keep, h0, this]
      · rfl
    ext n
    rcases lt_or_ge n 0 with hn | hn
    · have := congrArg (·.coeff n) h
      simp only [close_below _ _ hn] at this
      rw [HahnSeries.coeff_zero]; linear_combination this
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      cases m with
      | zero => exact h0
      | succ m =>
        have := congrArg (·.coeff ((m + 1 : ℕ) : ℤ)) h
        simp only [close_coeff, carry, hu, add_zero, zero_add] at this
        rw [HahnSeries.coeff_zero]
        split_ifs at this with e
        · by_contra hp
          rw [keep, if_neg hp] at this
          have two : (2 : K) * p.coeff ((m + 1 : ℕ) : ℤ) = 0 := by linear_combination this
          exact hp ((mul_eq_zero.1 two).resolve_left two_ne_zero)
        · linear_combination this
  · intro h
    rw [h, close_plain (fun n _ => by simp), zero_add]

end Distinctions.LedgerMemory
