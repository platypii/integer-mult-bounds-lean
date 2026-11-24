module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Packing an interval with the scheduled child's width conjugates its transpose
to the installed operation on the parent payload. -/
theorem BandMoveAt.packedTranspose {p : CutoffNodeInput} {eligible} (op : BandMoveAt p eligible)
    (interval : Descriptor) (size : volume prime interval = p.cells) (width : op.record.width = interval.width) :
    let pack := packedChildPosition interval size
    ∀ x : Fin p.cells → ZMod 2, ∀ k, op.apply x (pack k) =
      Shared50RecursiveNodeRows.transpose (one_dvd interval.rows) (x ∘ pack) k := by
  intro pack x
  have coords : InheritedIntervalPositions interval op.record op.mass pack := by
    intro k
    exact (packActive_packed op.child.node.width
      (CopyChildLayout.spectators op.child.node) ((pack k).cast op.mass.symm)).symm
  exact (coords.transpose_iff width x (op.apply x)).2 rfl

theorem copyPackedWidth (p : CutoffNodeInput) (stage : Fin 9) (phase : StageRun)
    (j : CopyIndex) {eligible} (op : BandMoveAt p eligible) (position : op.index = copyChildPosition (stage,phase,j)) :
    op.record.width = (phaseIntervalChild 0 7 (p.w+1) p.stageWidth).width := by
  change op.child.node.width = 7*(p.w+1)
  rw [op.node,position]
  change nodeChildren5[_]*(p.node.width/64) = _
  rw [copyChildPosition_rank,p.width,Nat.mul_div_cancel_left _ (by decide : 0 < 64)]

end IntegerMultBounds.MathlibTM2.M6.BitNode
