module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandSupplier
public import IntegerMultBounds.MathlibTM2.M6.BitNodeSeedWords

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Recursive entry on the rows and header words materialized by a scheduled MOVE. -/
def HeaderRowRun {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (code : Pr P T Q prime U)
    (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T)
    (c : CutoffNodeInput) (price : ℕ) : Prop :=
  ∀ (x : Fin 142081 → Fin c.cells → ZMod 2) u S,
    ParentStageWords (fun j => src (j.castAdd 2)) src c.cells x S →
    (∀ j, S.R (headers j) = nodeSeedWords c j) →
    (S.R (cmp 0)).length = c.w → S.R (cmp 1) = binSyms c.root.width.size c.cutoff →
    (∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []) →
    ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n price ∧
      ∃ y, ParentStageWords (fun j => dst (j.castAdd 2)) dst c.cells y F ∧ packedChildOutput (c.w+1) c.cells x y

theorem headerRowDispatch {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (entry : P)
    (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T)
    (wide band : Pr P T Q prime U) (installed : host entry = recursiveBandDispatch cmp wide band)
    (price : CutoffNodeInput → ℕ) :
    let run := fun code => HeaderRowRun host code src dst headers cmp
    let work := fun c : CutoffNodeInput => price c-(10000*c.cells+2)
    (∀ c, 10000*c.cells+2 ≤ price c) →
    (∀ c : CutoffNodeInput, 49*(c.w+1) ≤ 64*c.cutoff → run band c (work c)) →
    (∀ p : CutoffNodeInput, 64*p.cutoff < 49*(p.w+1) →
      (∀ i (c : CutoffNodeInput), c.node = scheduledChild prime p.node i → run (.call entry) c (price c)) →
      run wide p (work p)) →
    ∀ c, run (.call entry) c (price c) := by
  intro run work fee base step
  let Job := Σ c : CutoffNodeInput, Fin 142081 → Fin c.cells → ZMod 2
  let ready := fun (a : Job) (S : Stacks T prime) =>
    ParentStageWords (fun j => src (j.castAdd 2)) src a.1.cells a.2 S ∧
    (∀ j, S.R (headers j) = nodeSeedWords a.1 j) ∧
    (S.R (cmp 0)).length = a.1.w ∧ S.R (cmp 1) = binSyms a.1.root.width.size a.1.cutoff ∧
    ∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []
  let result := fun (a : Job) (_ F : Stacks T prime) => ∃ y,
    ParentStageWords (fun j => dst (j.castAdd 2)) dst a.1.cells y F ∧ packedChildOutput (a.1.w+1) a.1.cells a.2 y
  have dispatch := recursiveDispatchCalls cmp host entry wide band installed (fun a : Job => a.1)
    ready result (fun a => price a.1) (fun a => fee a.1) (fun _ _ valid => valid.2.2)
    (by
      rintro a fits u S ⟨rows,words,clock,cut,free⟩
      exact base a.1 fits a.2 u S rows words clock cut free)
    (by
      rintro a above children u S ⟨rows,words,clock,cut,free⟩
      apply step a.1 above _ a.2 u S rows words clock cut free
      intro i c child x v D input directory width cutoff empty
      exact children i ⟨c,x⟩ child v D ⟨input,directory,width,cutoff,empty⟩)
  intro c x u S rows words clock cut free
  exact dispatch ⟨c,x⟩ u S ⟨rows,words,clock,cut,free⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
