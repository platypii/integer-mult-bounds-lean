module

public import IntegerMultBounds.MathlibTM2.M6.BitBasisRankCall
public import IntegerMultBounds.MathlibTM2.M6.BitScalarMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine FlatCoordinateLayout M8.RevMachine
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Restrict an owner word to one contiguous phase block at fixed outer coordinates. -/
noncomputable def phaseBlockCell (M : ℕ) (v : Descriptor) (width : v.width = 64)
    (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH) :
    Fin (M^16*(M^48*v.between*M^64*v.afterD)) → Fin (volume M v) :=
  let block := finProdFinEquiv (finProdFinEquiv (a,row),before)
  fun j => (finProdFinEquiv (block,j)).cast (by simpa using phaseBasisBlocks_cost M v width 1)

/-- On each block the physical parent read is the same permutation that the
invocation specification uses for a paid MOVE. -/
theorem phaseBlockMove {w k : ℕ} (v : Descriptor) (width : v.width = 64)
    (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
    (owner : Fin 661 ↪ Fin k) (i : ℕ) (p : ℕ × ℕ) (checked : Geometry.Moves.CheckedPair p)
    (x : Fin k → Fin (volume (prime^w) v) → ZMod 2) (y : Fin (volume (prime^w) v) → ZMod 2)
    (read : parentRead (w := w) v (AffineFieldProgram.run (selectedWord w p)) (x (owner (paidRegister i))) y) :
    let cell := phaseBlockCell (prime^w) v width a row before
    let restrict := fun (data : Fin k → Fin (volume (prime^w) v) → ZMod 2) j => data j ∘ cell
    restrict (Function.update x (owner (paidRegister i)) y) = moveOwnerEffect (w := w) (W := (prime^w)^48*v.between*(prime^w)^64*v.afterD) owner (restrict x) i p := by
  intro cell restrict
  have commute : restrict (Function.update x (owner (paidRegister i)) y) =
      Function.update (restrict x) (owner (paidRegister i)) (y ∘ cell) := by
    funext j
    by_cases eq : j = owner (paidRegister i) <;> simp [restrict,eq]
  rw [commute]
  apply moveOwnerEffect_of_exec (w := w) (W := (prime^w)^48*v.between*(prime^w)^64*v.afterD) _ _ _ _ checked
  intro s j
  obtain ⟨⟨hm,post⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨hm,t⟩,rfl⟩ := finProdFinEquiv.surjective hm
  obtain ⟨⟨h,mid⟩,rfl⟩ := finProdFinEquiv.surjective hm
  let idle := Fin.append (coordinates h) (coordinates t)
  have eq := read a row before mid post idle s
  dsimp only [idle] at eq
  simp only [phaseBasisBlock_index v width,rank_coordinates] at eq
  simp only [restrict,Function.comp_apply,copyAddress_index]
  rw [← ext_apply y,← ext_apply (x (owner (paidRegister i)))]
  have address (u : Fin 16 → ZMod (prime^w)) (j : Fin ((prime^w)^48*v.between*(prime^w)^64*v.afterD)) :
      (cell (FlatCoordinateLayout.index u j)).val =
        ((a.val*v.rows+row.val)*v.beforeH+before.val)*((prime^w)^16*((prime^w)^48*v.between*(prime^w)^64*v.afterD))+
          (FlatCoordinateLayout.index u j).val := by
    simp only [cell,phaseBlockCell,Fin.val_cast,finProdFinEquiv,Equiv.coe_fn_mk]
    ring
  rw [address,address]
  exact eq

/-- Reading a complete physical sweep on one prefix block gives the prescribed
invocation output, including the scalar suffix after the last paid edge. -/
theorem phaseBlockOutput {w : ℕ} (v : Descriptor) (width : v.width = 64)
    (stage : Fin 9) (run : Fin 32 × Fin 5) (afterCopy : Bool) :
    let schedule := selectedPhaseSchedule afterCopy
    let J := Fin schedule.1.length
    let owner : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage run.1 run.2,ownerTape_injective ..⟩
    let index := selectedPhaseIndex afterCopy
    let edge := fun j : J => (Geometry.Moves.phaseEdges.filter positiveMove)[(index j).val]
    let target := fun j : J => owner (paidRegister (index j).val)
    let X := Fin 142081 → Fin (volume (prime^w) v) → ZMod 2
    ∀ (x y : X), (List.finRange _).foldr (fun (j : J) tail (a : X) =>
      let b := schedule.1[j.val].1.foldl (scalarOwnerEffect owner) a
      ∃ word, parentRead v (AffineFieldProgram.run (selectedWord w (edge j))) (b (target j)) word ∧
        tail (Function.update b (target j) word)) (fun a => schedule.2.foldl (scalarOwnerEffect owner) a = y) x →
    ∀ a row before, let cell := phaseBlockCell (prime^w) v width a row before
      (fun j => y j ∘ cell) = invocationPhaseOutput (w := w) stage run afterCopy (fun j => x j ∘ cell) := by
  intro schedule J owner index edge target X x y trace a row before cell
  let restrict := fun (b : X) j => b j ∘ cell
  have gates (gs : List RawGate) (b : X) :
      restrict (gs.foldl (scalarOwnerEffect owner) b) = gs.foldl (scalarOwnerEffect owner) (restrict b) := by
    induction gs generalizing b with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      apply congrArg (fun z => gs.foldl (scalarOwnerEffect owner) z)
      funext j l
      by_cases hit : ∃ i, owner i = j <;> simp [restrict,scalarOwnerEffect,hit]
  let start := if afterCopy then ((Frames.edges (sectionD++sectionA) (Frames.snapshot Frames.initialRefs)).filter positiveMove).length else 0
  let move := moveOwnerEffect (w := w) (W := (prime^w)^48*v.between*(prime^w)^64*v.afterD) owner
  change restrict y = _
  rw [show invocationPhaseOutput (w := w) stage run afterCopy (restrict x) =
    schedule.2.foldl (scalarOwnerEffect owner) ((List.finRange _).foldl
      (fun z (j : J) => move (schedule.1[j.val].1.foldl (scalarOwnerEffect owner) z) (start+j.val) schedule.1[j.val].2) (restrict x)) by
      unfold invocationPhaseOutput
      with_unfolding_all exact (indexedPhase_fold (scalarOwnerEffect owner) move
        (if afterCopy then sectionB++sectionC else sectionD++sectionA)
        (if afterCopy then Frames.scatterFinish Frames.beforeScatter else Frames.snapshot Frames.initialRefs) (restrict x) start).symm]
  generalize List.finRange schedule.1.length = js at trace ⊢
  induction js generalizing x with
  | nil =>
    exact (congrArg restrict trace.symm).trans (gates _ _)
  | cons j js ih =>
    obtain ⟨word,read,rest⟩ := trace
    rw [List.foldl_cons]
    have certified := Geometry.Moves.phase_checked (edge j)
      (List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove) (index j).isLt)).1
    have same := phaseBlockMove v width a row before owner (index j).val (edge j) certified _ word read
    change restrict _ = move (restrict _) (index j).val (edge j) at same
    rw [gates] at same
    have idx : (index j).val = start+j.val := (selectedPhaseIndex_spec afterCopy j).1
    have pair : edge j = schedule.1[j.val].2 := (selectedPhaseIndex_spec afterCopy j).2
    have finish := same.trans (congrArg₂ (move (schedule.1[j.val].1.foldl (scalarOwnerEffect owner) (restrict x))) idx pair)
    rw [ih _ rest,finish]

end IntegerMultBounds.MathlibTM2.M6.BitNode
