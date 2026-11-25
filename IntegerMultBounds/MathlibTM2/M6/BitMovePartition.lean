module

public import IntegerMultBounds.MathlibTM2.M6.BitScalarMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

private theorem appendDirectory {m n t : ℕ} (size : m+n = t) (left : Fin m → Fin t) (right : Fin n → Fin t)
    (l : ∀ i, (left i).val = i.val) (r : ∀ i, (right i).val = m+i.val) :
    ∃ e : Fin m ⊕ Fin n ≃ Fin t, (∀ i, e (.inl i) = left i) ∧ (∀ i, e (.inr i) = right i) := by
  exact ⟨finSumFinEquiv.trans (finCongr size),fun i => Fin.ext (l i).symm,fun i => Fin.ext (r i).symm⟩

/-- The two MOVE lists partition the invocation directory in execution order.
The equivalence lets both phases use their exact slots on a common tape bank. -/
theorem selectedMovePartition :
    let J := fun b => Fin (selectedPhaseSchedule b).1.length
    ∃ e : J false ⊕ J true ≃ MoveIndex,
      (∀ i, e (.inl i) = selectedPhaseIndex false i) ∧
      (∀ i, e (.inr i) = selectedPhaseIndex true i) := by
  intro J
  have size : (selectedPhaseSchedule false).1.length+(selectedPhaseSchedule true).1.length =
      (Geometry.Moves.phaseEdges.filter positiveMove).length := by
    have lengthOf {α β : Type} (xs ys : List (α × β)) (zs : List β)
        (eq : (xs++ys).map Prod.snd = zs) : xs.length+ys.length = zs.length := by
      simpa only [List.length_map,List.length_append] using congrArg List.length eq
    unfold selectedPhaseSchedule
    exact lengthOf _ _ _ invocationMoveBlocks_order
  apply appendDirectory size (selectedPhaseIndex false) (selectedPhaseIndex true)
  · intro i
    exact ((selectedPhaseIndex_spec false i).1).trans (Nat.zero_add _)
  · intro i
    have count (gs : List RawGate) (cur : ℕ → ℕ) :
        (phaseMoveBlocks gs cur).1.length = ((Frames.edges gs cur).filter positiveMove).length := by
      simpa only [List.length_map] using congrArg List.length (phaseMoveBlocks_spec gs cur).1
    have pre : (selectedPhaseSchedule false).1.length = ((Frames.edges (sectionD++sectionA) (Frames.snapshot Frames.initialRefs)).filter positiveMove).length := by
      unfold selectedPhaseSchedule
      exact count _ _
    exact (selectedPhaseIndex_spec true i).1.trans (congrArg (·+i.val) pre.symm)

/-- The two scalar phase bills charge every global MOVE occurrence exactly once. -/
theorem selectedMovePrice_sum (price : MoveIndex → ℕ) :
    (List.ofFn (fun i => price (selectedPhaseIndex false i))).sum+
      (List.ofFn (fun i => price (selectedPhaseIndex true i))).sum = (List.ofFn price).sum := by
  obtain ⟨e,left,right⟩ := selectedMovePartition
  simp only [List.sum_ofFn,← left,← right]
  rw [← Fintype.sum_sum_type (fun i => price (e i))]
  exact e.sum_comp price

end IntegerMultBounds.MathlibTM2.M6.BitNode
