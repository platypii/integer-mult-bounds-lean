module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- The COPY basis passes see the rank-seven interval in physical order.
Packing the interval's H and D coordinates gives the exact permutation
under which the installed child computes the required transpose. -/
theorem copyPackedTranspose (p : CutoffNodeInput) (stage : Fin 9) (phase : StageRun)
    (j : CopyIndex) {eligible : Fin nodeChildren5.length → Prop} (op : BandMoveAt p eligible) (position : op.index = copyChildPosition (stage,phase,j)) :
    let interval := phaseIntervalChild 0 7 (p.w+1) p.stageWidth
    let size := phaseIntervalChild_volume (by decide : 0 ≤ 7) (by decide : 7 ≤ 8) (p.w+1) p.stageWidth
    let pack := (packedChildPosition interval size).trans (finCongr p.stageCells)
    ∀ x : Fin p.cells → ZMod 2, ∀ k, op.apply x (pack k) =
      Shared50RecursiveNodeRows.transpose (one_dvd interval.rows) (x ∘ pack) k := by
  intro interval size pack
  have packed k : (pack k).val = (CopyChildLayout.packActive interval k).val := rfl
  have width : op.record.width = interval.width := by
    change op.child.node.width = 7*(p.w+1)
    rw [op.node,position]
    change nodeChildren5[_]*(p.node.width/64) = _
    rw [copyChildPosition_rank,p.width,Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  have coords : InheritedIntervalPositions interval op.record op.mass pack := by
    intro k
    exact (packed k).symm.trans (packActive_packed op.child.node.width
      (CopyChildLayout.spectators op.child.node) ((pack k).cast op.mass.symm)).symm
  intro x
  exact (coords.transpose_iff width x (op.apply x)).2 rfl

end IntegerMultBounds.MathlibTM2.M6.BitNode
