module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledCopyPack

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

local notation "N" => rowSwapBlock.tapes+35

def PackedIntervalRun [M8.Machine.Net] {P U : Type} {T Q : ℕ}
    (body : P → Pr P T Q prime U) (worker : Pr P T Q prime U) (slot : Fin T)
    (code : Pr P (N+T) Q prime U) (setup swaps rate lo hi axes W : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ axes)
    (p : CutoffNodeInput) {eligible} (op : BandMoveAt p eligible) : Prop :=
    let ports := Fin.castAddEmb T (n := N)
    let source := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let place := Record.payloadBank source slot
    let host := fun j => embProg place id (body j)
    let M := prime^(p.w+1)
    let lane := phaseIntervalChild lo hi (p.w+1) W axes
    let size := intervalChild_volume ordered fits (p.w+1) W
    let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := axes+axes)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks (N+T) prime => ∀ k : Fin N, 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
    ∀ (record : List (Fin (prime+4))) (dest : ℤ → Fin 4) (q : ℤ) (price : ℕ) (valid : Stacks T prime → Prop),
    (∀ {S F}, (∀ k, k ≠ slot → F.L k = S.L k ∧ F.R k = S.R k) → valid S → valid F) →
    (∀ (x : Fin p.cells → ZMod 2) (u : HS T Q prime U) (S : Stacks T prime), RecordPayload slot (fun _ => blank) 0 x S → valid S →
      ∃ z F n, Exec body worker (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n (price+3*cleanupWeight (S.L slot) (S.R slot)) ∧
        RecordPayload slot (fun _ => blank) 0 (op.apply x) F ∧ valid F) →
    ∀ (input : Fin (volume prime lane) → ZMod 2) (u : HS (N+T) Q prime U) (S : Stacks (N+T) prime),
    ready record dest q (fun i => input (i.cast size.symm)) S → clean S → valid (embStk place S) →
    ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+3*cleanupWeight (S.L ((scheduledRecordPorts ports) 24)) (S.R ((scheduledRecordPorts ports) 24))+
        rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
      ready record dest q (fun i => Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) input (i.cast size.symm)) F ∧
      clean F ∧ valid (embStk place F)

/-- The recursive interval child shares exactly record tape 24 with the field
permutations. Its caller's descriptor, destination, and swap scratch survive
the call even when the child uses its whole private bank. -/
theorem intervalPayloadBank [M8.Machine.Net] {P U : Type} {T Q : ℕ}
    (body : P → Pr P T Q prime U) (worker : Pr P T Q prime U) (slot : Fin T)
    (capacity : rowSwapBlock.states ≤ Q) (lo hi axes : ℕ) (positive : 0 < axes) (ordered : lo ≤ hi) (fits : hi ≤ axes) :
    ∃ (code : Pr P (N+T) Q prime U) (setup swaps rate : ℕ), ∀ (p : CutoffNodeInput) {eligible} (op : BandMoveAt p eligible),
      ∀ W, 0 < W → (prime^(p.w+1))^(axes+axes)*W = p.cells →
      op.record.width = (phaseIntervalChild lo hi (p.w+1) W axes).width →
      PackedIntervalRun body worker slot code setup swaps rate lo hi axes W ordered fits p op := by
  let ports := Fin.castAddEmb T (n := N)
  let source := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
  let place := Record.payloadBank source slot
  let host := fun j => embProg place id (body j)
  have shared : place slot = ports source := Record.payloadBank_shared ..
  have recordPort : (scheduledRecordPorts ports) 24 = ports source := rfl
  have apart (k : Fin T) (i : Fin N) : k.natAdd N ≠ ports i := by
    intro eq
    have h := congrArg Fin.val eq
    change N+k.val = i.val at h
    omega
  have priv k (h : k ≠ slot) : place k = k.natAdd N := Record.payloadBank_private _ _ _ h
  obtain ⟨code,setup,swaps,rate,pack⟩ := scheduledIntervalPack (embProg place id worker) ports capacity lo hi axes ordered fits positive
  refine ⟨code,setup,swaps,rate,?_⟩
  intro p eligible op W pos cells width
  unfold PackedIntervalRun
  intro _ _ _ _ M lane size ready clean record dest q price valid transfer child
  intro input start initial words clear available
  have preserve {S F : Stacks (N+T) prime}
      (frame : ∀ j, (∀ i, ports i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) :
      valid (embStk place S) → valid (embStk place F) := by
    apply transfer
    intro k ne
    simpa only [embStk,Function.comp_apply,priv k ne] using frame (k.natAdd N) (fun i => (apart k i).symm)
  refine pack host p op W pos cells width record dest q price
    (fun S => valid (embStk place S)) (fun S => valid (embStk place S)) (fun S => valid (embStk place S))
    (fun frame _ => preserve frame) (fun frame => preserve frame) ?_ input start initial words clear available
  · intro x u S stored free fresh
    have data : RecordPayload slot (fun _ => blank) 0 x (embStk place S) := by
      apply castPayload cells
      intro k
      simpa only [embStk,Function.comp_apply,shared,recordPort,List.map_ofFn] using stored.src k
    obtain ⟨v,D,n,exec,user,bill,out,ok⟩ := child x (embDn place u) _ data fresh
    obtain ⟨z,F,run,_,same,view,frame⟩ := exec_emb (body' := host) (ι := id) place.injective
      (fun _ => rfl) exec u rfl S rfl
    subst D
    have preserved (i : Fin N) (h : i ≠ source) := frame (ports i) (fun k => by
      by_cases ne : k = slot
      · subst k
        rw [shared]
        exact ports.injective.ne h.symm
      · rw [priv k ne]
        exact apart _ _)
    refine ⟨z,F,n,run,same.trans user,?_,?_,?_,ok⟩
    · change CleanupBound (embStk place S) (embStk place F) n (price+3*cleanupWeight (S.L (place slot)) (S.R (place slot))) at bill
      rw [shared] at bill
      exact CleanupBound.place place frame bill
    · apply stored.returnPayload (fun i ne => preserved _ (fun eq => ne (Fin.ext (congrArg (fun j : Fin N => j.val) eq))))
      intro k
      have word := recordPayload_castInput cells _ _ _ out k
      simpa only [embStk,Function.comp_apply,shared,recordPort,List.map_ofFn] using word.symm
    · intro i hi
      have ne : i ≠ source := fun eq => by subst i; change 35 ≤ 24 at hi; omega
      obtain ⟨l,r⟩ := preserved i ne
      exact ⟨l.trans (free i hi).1,r.trans (free i hi).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
