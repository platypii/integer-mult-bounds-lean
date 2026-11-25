module

public import IntegerMultBounds.MathlibTM2.M6.BitParentSeededOwner
public import IntegerMultBounds.MathlibTM2.M6.BitDescriptorRowLeaf

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Dispatch a rank child directly on the owner's tape. Its active prefix
and suffix enclose the inactive digits and the parent's middle dimension. -/
theorem parentRankCall [M8.Machine.Net] {Config P U : Type} {Q N : ℕ}
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (active : P → Pr P (72+N) Q prime U) (entry : P) (L : ℕ) :
    ∃ (C M : ℕ) (R : Type) (table : R → Pr R (72+M) Q prime U),
    ∀ (r : Fin 65) (v : Config → Descriptor) (w digits cutoff budget : Config → ℕ),
    (∀ c, (v c).width = 64*w c) → (∀ c, 0 < volume prime (v c)) → (∀ c, 0 < r.val*w c) →
    (∀ c, (r.val*w c).size ≤ digits c) → (∀ c, cutoff c < 2^digits c) →
    (∀ c, digits c ≤ L*volume prime (v c)) →
    let lane := fun c => headerView (v c) 0 0 (w c) (.rank r)
    let cut := fun c => binSyms (digits c) (cutoff c)
    let wide := fun c => {lane c with afterD := (lane c).afterD*142080}
    let bank := Fin.natAddEmb 29 (m := 72+M)
    let slot := bank ((24 : Fin 72).castAdd M)
    let host := fun p => embProg bank id (table p)
    (∀ c, cutoff c < r.val*w c → IntervalWorkerExec active entry (lane c) 0 0 (budget c) (cut c)) →
    ∃ rate code, ∀ c word u S, RecordPayload slot (fun _ => blank) 0 word S →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed M (v c) (cut c)).L j ∧
        S.R j = (parentOwnerSeed M (v c) (cut c)).R j) →
      let cells := volume prime (v c)
      let price := if cutoff c < r.val*w c then budget c else C*(r.val*w c)*(cells*142080)
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*cells + (28*digits c+35+price)) ∧
        RecordPayload slot (fun _ => blank) 0 (Shared50RecursiveNodeRows.transpose (one_dvd (wide c).rows) word) F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨C,M,R,table,root,dispatch⟩ := stoppedIntervalDispatch capacity mergeCap L active entry
  refine ⟨C,M,R,table,?_⟩
  intro r v w digits cutoff budget width live pos size limit length lane cut wide bank slot host recurse
  let price := fun c => 28*digits c+35+
    (if cutoff c < r.val*w c then budget c else C*(r.val*w c)*(volume prime (v c)*142080))
  apply parentSeededOwner 0 0 le_rfl (Nat.zero_le _) v w width live cut L
    (fun c => by simpa only [cut,length_binSyms] using length c) table root price (.rank r)
  intro c
  have vol : volume prime (lane c) = volume prime (v c) := rankView_volume _ _ _ _ (width c) _
  have childWidth : (lane c).width = r.val*w c := rfl
  have bound : digits c ≤ L*(volume prime (lane c)*142080) := by
    rw [vol,← Nat.mul_assoc]
    exact (length c).trans (Nat.le_mul_of_pos_right _ (by decide))
  have run := dispatch (lane c) 0 0 (digits c) (cutoff c) (budget c) (vol ▸ live c)
    (childWidth ▸ pos c) (childWidth ▸ size c) (limit c) bound (recurse c)
  simpa only [vol,childWidth] using run

end IntegerMultBounds.MathlibTM2.M6.BitNode
