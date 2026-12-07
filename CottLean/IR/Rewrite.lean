import CottLean.IR.Term

/-!
# Rules, steps, the loop, and the checker

A **rule** rewrites a term at its root, or does not apply. A **step** is one rule applied once, at one
position: it records the rule's name, the path to the position, the subterm before and after, and the
whole term that results. A pass is a list of rules, and running it is a loop of single steps.

* `steps rs t`: every step any rule of `rs` can take anywhere in `t`, children before their parent and
  left before right. This is the list an interactive solver would offer.
* `run rs t`: take the first step, then again from its result, until none applies. It returns the final
  term and the log of every step taken.
* `replay rs t log`: the auditor. It checks that each step in the log is one `rs` really offers at that
  point, and returns where the log ends. It does not trust `run`.

## What is proved, for any rule set

* `eval_step`: a step keeps the value, wherever it is taken, provided each rule keeps it at the root.
* `weight_step`: a step shrinks the weight, provided each rule shrinks it at the root. So `run` stops.
* `run_normal`: when `run` stops, no rule applies anywhere.
* `eval_run`, `eval_replay`: the loop's result, and any log the auditor accepts, keep the value.
* `replay_run`: the auditor accepts the loop's own log.
-/

namespace Cott.IR

/-- A rule: a rewrite at the root, with its name. -/
structure Rule where
  /-- The name logged for each step that uses it. -/
  name : String
  /-- The rewrite at the root, or `none` where it does not apply. -/
  apply : Term → Option Term

/-- Which child a path goes into. -/
inductive Dir where
  /-- The argument of a user function. -/
  | arg
  /-- The left operand. -/
  | left
  /-- The right operand. -/
  | right
  deriving DecidableEq, Repr

/-- One rule applied once, at one position. -/
structure Step where
  /-- The rule's name. -/
  rule : String
  /-- The path from the root to where it applied. -/
  path : List Dir
  /-- The subterm before. -/
  before : Term
  /-- The subterm after. -/
  after : Term
  /-- The whole term after. -/
  result : Term
  deriving DecidableEq, Repr

/-- The steps every rule can take at the root. -/
def rootSteps (rs : List Rule) (t : Term) : List Step :=
  rs.filterMap fun r => (r.apply t).map fun t' => ⟨r.name, [], t, t', t'⟩

/-- Move a step one level down, under `d`, rebuilding the parent with `mk`. -/
def Step.under (d : Dir) (mk : Term → Term) (s : Step) : Step :=
  { s with path := d :: s.path, result := mk s.result }

/-- Every step any rule can take anywhere in `t`: children before their parent, left before right. -/
def steps (rs : List Rule) : Term → List Step
  | t@(.app f a) => (steps rs a).map (Step.under .arg (.app f)) ++ rootSteps rs t
  | t@(.add a b) => (steps rs a).map (Step.under .left (.add · b)) ++
      (steps rs b).map (Step.under .right (.add a)) ++ rootSteps rs t
  | t@(.mul a b) => (steps rs a).map (Step.under .left (.mul · b)) ++
      (steps rs b).map (Step.under .right (.mul a)) ++ rootSteps rs t
  | t@(.div a b) => (steps rs a).map (Step.under .left (.div · b)) ++
      (steps rs b).map (Step.under .right (.div a)) ++ rootSteps rs t
  | t => rootSteps rs t

theorem mem_rootSteps {rs : List Rule} {t : Term} {s : Step} (h : s ∈ rootSteps rs t) :
    ∃ r ∈ rs, r.apply t = some s.result := by
  simp only [rootSteps, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, t', ht', rfl⟩ := h
  exact ⟨r, hr, ht'⟩

/-! ## A step keeps the value -/

section Eval

variable {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R)

/-- A step keeps the value, wherever it is taken, if every rule keeps it at the root. -/
theorem eval_step {rs : List Rule}
    (hrs : ∀ r ∈ rs, ∀ t t', r.apply t = some t' → eval I t = eval I t') :
    ∀ (t : Term) (s : Step), s ∈ steps rs t → eval I s.result = eval I t := by
  intro t
  induction t with
  | app f a iha =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨s', hs', rfl⟩ | hs
    · simp [Step.under, eval, iha s' hs']
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | add a b iha ihb =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩) | hs
    · simp [Step.under, eval, iha s' hs']
    · simp [Step.under, eval, ihb s' hs']
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | mul a b iha ihb =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩) | hs
    · simp [Step.under, eval, iha s' hs']
    · simp [Step.under, eval, ihb s' hs']
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | div a b iha ihb =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩) | hs
    · simp [Step.under, eval]
    · simp [Step.under, eval]
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | int n =>
    intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | basis b =>
    intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | omega =>
    intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | var x =>
    intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | c re im =>
    intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm
  | sd re hy =>
    intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact (hrs r hr _ _ h).symm

end Eval

/-! ## A step shrinks the weight -/

/-- Every rule of `rs` shrinks the weight at the root. -/
def Shrinks (rs : List Rule) : Prop :=
  ∀ r ∈ rs, ∀ t t', r.apply t = some t' → t'.weight < t.weight

/-- A step shrinks the weight, wherever it is taken. -/
theorem weight_step {rs : List Rule} (hrs : Shrinks rs) :
    ∀ (t : Term) (s : Step), s ∈ steps rs t → s.result.weight < t.weight := by
  intro t
  induction t with
  | app f a iha =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨s', hs', rfl⟩ | hs
    · have := iha s' hs'; simp [Step.under, Term.weight]; omega
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | add a b iha ihb =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩) | hs
    · have := iha s' hs'; simp [Step.under, Term.weight]; omega
    · have := ihb s' hs'; simp [Step.under, Term.weight]; omega
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | mul a b iha ihb =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩) | hs
    · have := iha s' hs'; simp [Step.under, Term.weight]; omega
    · have := ihb s' hs'; simp [Step.under, Term.weight]; omega
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | div a b iha ihb =>
    intro s hs
    simp only [steps, List.mem_append, List.mem_map] at hs
    rcases hs with (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩) | hs
    · have := iha s' hs'; simp [Step.under, Term.weight]; omega
    · have := ihb s' hs'; simp [Step.under, Term.weight]; omega
    · obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | int n => intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | basis b => intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | omega => intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | var x => intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | c re im => intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h
  | sd re hy => intro s hs; obtain ⟨r, hr, h⟩ := mem_rootSteps hs; exact hrs r hr _ _ h

/-! ## The loop -/

/-- Take the first step, then again from its result, until none applies. Returns the final term and the
log of every step. -/
def run (rs : List Rule) (hrs : Shrinks rs) (t : Term) : Term × List Step :=
  match h : steps rs t with
  | [] => (t, [])
  | s :: _ =>
    have : s.result.weight < t.weight := weight_step hrs t s (by rw [h]; exact List.mem_cons_self ..)
    let r := run rs hrs s.result
    (r.1, s :: r.2)
termination_by t.weight

theorem run_of_nil {rs : List Rule} {hrs : Shrinks rs} {t : Term} (h : steps rs t = []) :
    run rs hrs t = (t, []) := by
  rw [run]; split
  · rfl
  · next s tail h' => rw [h] at h'; cases h'

theorem run_of_cons {rs : List Rule} {hrs : Shrinks rs} {t : Term} {s : Step} {tail : List Step}
    (h : steps rs t = s :: tail) :
    run rs hrs t = ((run rs hrs s.result).1, s :: (run rs hrs s.result).2) := by
  rw [run]; split
  · next h' => rw [h] at h'; cases h'
  · next s' tail' h' => rw [h] at h'; injection h' with h1 h2; subst h1; rfl

/-- When `run` stops, no rule applies anywhere. -/
theorem run_normal (rs : List Rule) (hrs : Shrinks rs) (t : Term) :
    steps rs (run rs hrs t).1 = [] := by
  induction t using run.induct rs hrs with
  | case1 t h => rw [run_of_nil h]; exact h
  | case2 t s rest h _ ih => rw [run_of_cons h]; exact ih

/-- The auditor: check each step against what `rs` offers at that point, and return where the log
ends. -/
def replay (rs : List Rule) : Term → List Step → Option Term
  | t, [] => some t
  | t, s :: log => if s ∈ steps rs t then replay rs s.result log else none

/-- The auditor accepts the loop's own log, and it ends where the loop does. -/
theorem replay_run (rs : List Rule) (hrs : Shrinks rs) (t : Term) :
    replay rs t (run rs hrs t).2 = some (run rs hrs t).1 := by
  induction t using run.induct rs hrs with
  | case1 t h => rw [run_of_nil h]; rfl
  | case2 t s rest h _ ih =>
    rw [run_of_cons h]
    simp only [replay, h, List.mem_cons_self, ↓reduceIte]
    exact ih

section Eval

variable {R : Type*} [Add R] [Mul R] [IntCast R] (I : Interp R)

/-- Any log the auditor accepts keeps the value. -/
theorem eval_replay {rs : List Rule}
    (hrs : ∀ r ∈ rs, ∀ t t', r.apply t = some t' → eval I t = eval I t') :
    ∀ (log : List Step) (t t' : Term), replay rs t log = some t' → eval I t' = eval I t := by
  intro log
  induction log with
  | nil => intro t t' h; simp only [replay, Option.some.injEq] at h; rw [h]
  | cons s log ih =>
    intro t t' h
    simp only [replay] at h
    split_ifs at h with hs
    rw [ih _ _ h, eval_step I hrs t s hs]

/-- The loop keeps the value. -/
theorem eval_run {rs : List Rule} (hrs : Shrinks rs)
    (hsound : ∀ r ∈ rs, ∀ t t', r.apply t = some t' → eval I t = eval I t') (t : Term) :
    eval I (run rs hrs t).1 = eval I t :=
  eval_replay I hsound _ t _ (replay_run rs hrs t)

end Eval

end Cott.IR
