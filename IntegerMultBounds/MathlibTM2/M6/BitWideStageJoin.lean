module

public import IntegerMultBounds.MathlibTM2.M6.BitPreparedWideStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode

/-- Two stages share their owner, parent-control, and source tapes. Each other
tape of the second stage starts in the new suffix. -/
theorem wideStageJoin {a b c m n : ℕ}
    (x : Fin a ↪ Fin m) (p : Fin b ↪ Fin m) (s : Fin c ↪ Fin m)
    (y : Fin a ↪ Fin n) (q : Fin b ↪ Fin n) (t : Fin c ↪ Fin n)
    (xp : ∀ i j, x i ≠ p j) (xs : ∀ i j, x i ≠ s j) (ps : ∀ i j, p i ≠ s j)
    (yq : ∀ i j, y i ≠ q j) (yt : ∀ i j, y i ≠ t j) (qt : ∀ i j, q i ≠ t j) :
    ∃ bank : Fin n ↪ Fin (m+n),
      (∀ i, bank (y i) = (x i).castAdd n) ∧
      (∀ i, bank (q i) = (p i).castAdd n) ∧
      (∀ i, bank (t i) = (s i).castAdd n) ∧
      ∀ j, (∀ i, y i ≠ j) → (∀ i, q i ≠ j) → (∀ i, t i ≠ j) → bank j = j.natAdd m := by
  let left := appendPorts x p xp
  let right := appendPorts y q yq
  have ls (i) j : left i ≠ s j := Fin.addCases (fun h => by simpa [left,appendPorts] using xs h j) (fun h => by simpa [left,appendPorts] using ps h j) i
  have rt (i) j : right i ≠ t j := Fin.addCases (fun h => by simpa [right,appendPorts] using yt h j) (fun h => by simpa [right,appendPorts] using qt h j) i
  let out := appendPorts left s ls
  let input := appendPorts right t rt
  obtain ⟨bank,shared,privateTape⟩ := adjacentStagePlacement out input
  refine ⟨bank,?_,?_,?_,?_⟩
  · intro i
    simpa [input,out,left,right,appendPorts] using shared ((i.castAdd b).castAdd c)
  · intro i
    simpa [input,out,left,right,appendPorts] using shared ((i.natAdd a).castAdd c)
  · intro i
    simpa [input,out,appendPorts] using shared (i.natAdd (a+b))
  · intro j oy oq ot
    apply privateTape
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [input,right,appendPorts] using oy i
      | right i => simpa [input,right,appendPorts] using oq i
    | right i => simpa [input,appendPorts] using ot i

end IntegerMultBounds.MathlibTM2.M6.BitNode
