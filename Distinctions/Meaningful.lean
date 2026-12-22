import Distinctions.Shared

/-!
# What one perspective collapses, another can show

A collapse is relative to the perspective that makes it. So a graph is judged by all its perspectives
together: it is `Meaningful` in a reading if every two of its nodes are told apart by *some* perspective. Any
number of nodes may share one pair and the graph is still meaningful (`fan_meaningful`), although with three
or more no single perspective shows it whole (`fan_no_whole_view`).
-/

namespace Distinctions

/-- Every distinction in the graph is seen from some perspective, not necessarily the same one. -/
def Meaningful {N V : Type*} (G : Net N) (A : Reading V) : Prop :=
  ∀ x y, x ≠ y → ∃ P : Perspective G A, P.val x ≠ P.val y

/-- Nodes `inl i`, one for each `i : I`, all opening into the one pair `{inr false, inr true}`. -/
def fan (I : Type*) : Net (I ⊕ Bool) where
  opens x p := (∃ i, x = .inl i) ∧ p = s(.inr false, .inr true)
  distinct := by rintro x p ⟨-, rfl⟩; simp

/-- The perspective that singles out the node `i`: it reads `i` as polarized and the others as split. -/
def single {I V : Type*} [DecidableEq I] (A : Reading V) (a b : V) (i : I) :
    Perspective (fan I) A where
  val
    | .inl j => A.join (if j = i then .polarize else .split) a b
    | .inr false => a
    | .inr true => b
  way
    | .inl j, _ => if j = i then .polarize else .split
    | .inr _, _ => .split
  joins := by rintro x p ⟨⟨j, rfl⟩, rfl⟩; simp
  opposite := by rintro x p q ⟨-, rfl⟩ ⟨-, rfl⟩ h; exact absurd rfl h

/-- **Any number of nodes can share a pair meaningfully**: given a foundation pair with void and unit
different, every two nodes of the fan are told apart by some perspective. -/
theorem fan_meaningful {I V : Type*} {A : Reading V} {a b : V}
    (h : Foundation A a b) (hvu : A.void ≠ A.unit) : Meaningful (fan I) A := by
  classical
  have side : ∀ (o : Op), A.join o a b ≠ a ∧ A.join o a b ≠ b := fun o => by
    rw [h.cancel]; exact ⟨(h.ne_neutral o).symm, (h.symm.ne_neutral o).symm⟩
  rintro (i | s) (j | t) hne
  · refine ⟨single A a b i, ?_⟩
    have hji : j ≠ i := fun e => hne (by rw [e])
    simpa [single, hji, h.cancel] using hvu.symm
  · refine ⟨single A a b i, ?_⟩
    cases t
    · exact (side _).1
    · exact (side _).2
  · refine ⟨single A a b j, ?_⟩
    cases s
    · exact (side _).1.symm
    · exact (side _).2.symm
  · by_cases hI : Nonempty I
    · obtain ⟨i⟩ := hI
      refine ⟨single A a b i, ?_⟩
      cases s <;> cases t <;> first | exact absurd rfl hne | exact h.distinct | exact h.distinct.symm
    · refine ⟨⟨fun | .inl _ => a | .inr false => a | .inr true => b, fun _ _ => .split, ?_, ?_⟩, ?_⟩
      · rintro x p ⟨⟨i, -⟩, -⟩; exact absurd ⟨i⟩ hI
      · rintro x p q ⟨⟨i, -⟩, -⟩; exact absurd ⟨i⟩ hI
      · cases s <;> cases t <;> first | exact absurd rfl hne | exact h.distinct | exact h.distinct.symm

/-- **No single perspective shows the whole fan** once three nodes share the pair, in any reading. -/
theorem fan_no_whole_view {I V : Type*} {A : Reading V} (P : Perspective (fan I) A) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ¬ Function.Injective P.val := by
  intro hP
  have o : ∀ i : I, (fan I).opens (.inl i) s(.inr false, .inr true) := fun i => ⟨⟨i, rfl⟩, rfl⟩
  rcases P.collapse_of_three (o i) (o j) (o k) with h | h | h
  · exact hij (Sum.inl_injective (hP h))
  · exact hik (Sum.inl_injective (hP h))
  · exact hjk (Sum.inl_injective (hP h))

/-- Both at once, on the clock: three nodes sharing a pair are a meaningful graph that no one perspective
shows whole. -/
theorem three_share : Meaningful (fan (Fin 3)) clock ∧
    ∀ P : Perspective (fan (Fin 3)) clock, ¬ Function.Injective P.val :=
  ⟨fan_meaningful clock_foundation clock_void_ne_unit,
    fun P => fan_no_whole_view P (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)⟩

end Distinctions
