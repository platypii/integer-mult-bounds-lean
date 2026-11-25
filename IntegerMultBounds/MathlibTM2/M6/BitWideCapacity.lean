module

public import IntegerMultBounds.MathlibTM2.M6.BitWideProgramBridge

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode

noncomputable def wideBankStates (piece : Piece) : ℕ := by
  classical
  exact if h : piece ∈ nodeProgram ∧ ((∃ d s, piece = .bridge d s) ∨ piece = .exchangeSides) then
    max (wideBankPiece piece h.1 h.2).choose (wideProgramBridge piece h.1 h.2).choose else 0

/-- One finite state capacity for every stage and scheduled bank operation. -/
noncomputable def wideNodeStates : ℕ := by
  classical
  exact max (Finset.univ.sup preparedWideStates) (nodeProgram.toFinset.sup wideBankStates)

theorem stageStates_le (stage : Fin 9) : preparedWideStates stage ≤ wideNodeStates :=
  (Finset.le_sup (f := preparedWideStates) (Finset.mem_univ stage)).trans (le_max_left ..)

theorem bankStates_le (piece : Piece) (mem : piece ∈ nodeProgram)
    (kind : (∃ d s, piece = .bridge d s) ∨ piece = .exchangeSides) :
    max (wideBankPiece piece mem kind).choose (wideProgramBridge piece mem kind).choose ≤ wideNodeStates := by
  classical
  have h := Finset.le_sup (f := wideBankStates) (List.mem_toFinset.mpr mem)
  simpa only [wideNodeStates,wideBankStates,dite_eq_left (And.intro mem kind)] using h.trans (le_max_right (Finset.univ.sup preparedWideStates) _)

end IntegerMultBounds.MathlibTM2.M6.BitNode
