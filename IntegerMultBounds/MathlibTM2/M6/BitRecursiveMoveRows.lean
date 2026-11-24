module

public import IntegerMultBounds.MathlibTM2.M6.BitPackedMoveCaller
public import IntegerMultBounds.MathlibTM2.Host.StateTransport

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Choose the split and return programs before installing the recursive table.
The intervening call is already priced at its caller entry. -/
theorem recursiveMoveRows {P U : Type} {T Q : ℕ}
    (bank : Fin (intervalSplitTapes+1) ↪ Fin T) (tmp buf : Fin T)
    (tmpOff : ∀ i, bank i ≠ tmp) (bufOff : ∀ i, bank i ≠ buf) (distinct : tmp ≠ buf)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (dst : Fin (142081+2) ↪ Fin T) (saved : Fin 3 ↪ Fin T)
    (apart : ∀ j i, saved j ≠ childReturnFan dst i) :
    let fan := (withHelperPort (intervalOwners 142080)).trans bank
    ∃ pack unpack : Pr P T Q prime U, ∀ (host : P → Pr P T Q prime U) (entry : P)
      {m price : ℕ} effect seed,
      PackedPieceHandoffWithCharge cleanupWeight m effect host (.call entry) fan dst seed price →
      0 < m → ∀ (x : Fin (m*142080) → ZMod 2) u (S : Stacks T prime),
      S.R (bank (Fin.succ 0)) = List.ofFn (fun i => SparseRoleCircuit.encode (x i)) →
      (∀ i, S.L (bank i) = []) → (∀ i, i ≠ Fin.succ 0 → S.R (bank i) = []) →
      S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
      (∀ j, (∀ i, fan i ≠ bank j) → seed.L (bank j) = [] ∧ seed.R (bank j) = []) →
      (∀ j, (∀ i, bank i ≠ j) → S.L j = seed.L j ∧ S.R j = seed.R j) →
      ∃ z F n y, Exec host ((pack.seq (.call entry)).seq unpack) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        effect (Fin.lastCases (fun _ => 0) (fun row i => x (finProdFinEquiv (i,row)))) y ∧
        RecordPayload (saved 0) (fun _ => blank) 0
          (fun k : Fin (m*142080) => let p := finProdFinEquiv.symm k; y p.2.castSucc p.1) F ∧
        ∀ js, js.Nodup → (∀ i, saved i ∈ js) →
          n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+price+1000000000*(m*142080) := by
  intro fan
  let empty : Empty → Pr Empty T Q prime U := Empty.elim
  let output := childReturnFan dst
  let ports := returnedMergeBank saved output apart
  obtain ⟨pack,split⟩ := exactSplitEntry empty bank tmp buf tmpOff bufOff distinct capacity
  obtain ⟨unpack,merge⟩ := placedChargedMergeReturn empty ports capacity
  refine ⟨stateMapProg id id Empty.elim pack,stateMapProg id id Empty.elim unpack,?_⟩
  intro host entry m price effect seed worker pos x u S source left free tl tr br unused stock
  obtain ⟨v,D,a,prep,user,steps,words,fresh,space,frame⟩ := split pos x u S source left free tl tr br
  obtain ⟨z,G,b,y,call,paid,same,out,action⟩ := worker _ v D words (by
    intro j off
    by_cases hit : ∃ i, bank i = j
    · obtain ⟨i,rfl⟩ := hit
      exact ⟨(fresh i off).1.trans (unused i off).1.symm,(fresh i off).2.trans (unused i off).2.symm⟩
    · have away := fun i eq => hit ⟨i,eq⟩
      exact ⟨(frame j away).1.trans (stock j away).1,(frame j away).2.trans (stock j away).2⟩)
  have returned : HelperFan output (fun r => y r.castSucc) G :=
    ParentStageWords.returnFan (bank := Function.Embedding.refl (Fin T)) out
  have owners := returnedMergeBank_owners saved output apart
  obtain ⟨last,F,t,finish,lastUser,payload,_,_,cost⟩ := merge pos _ z G (owners ▸ returned)
  rw [show ports 0 = saved 0 from returnedMergeBank_target ..] at payload
  have lift {c s f n} (run : Exec empty c s n f) :=
    stateMap_exec id id (fun _ => rfl) Empty.elim (body' := host) (fun e => nomatch e) run
  refine ⟨last,F,_,y,((lift prep).seq call).seq (lift finish),lastUser.trans (same.trans user),action,payload,?_⟩
  intro js nd cover
  have covered : ∀ i ∈ [0,mergeInnerPort 0,mergeInnerPort 1], ports i ∈ js := by
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · rw [show ports 0 = saved 0 from returnedMergeBank_target ..]
      exact cover 0
    · rw [show ports (mergeInnerPort 0) = saved 1 from returnedMergeBank_inner saved output apart 0]
      exact cover 1
    · rw [show ports (mergeInnerPort 1) = saved 2 from returnedMergeBank_inner saved output apart 1]
      exact cover 2
  let extra := 4*(301*(m*142080)+2)+4
  have growth := placedCleanup_cost_le bank S D cleanupWeight 0 ((intervalSplitTapes+1)*extra) frame (by
    intro is unique
    have each (i : Fin (intervalSplitTapes+1)) (_ : i ∈ is) :
        cleanupWeight (D.L (bank i)) (D.R (bank i)) ≤ extra := by
      have h := space i
      dsimp [cleanupWeight,extra]
      omega
    have total := List.sum_le_sum each
    simp only [List.map_const',List.sum_replicate_nat] at total
    have count : is.length ≤ intervalSplitTapes+1 := by simpa using unique.length_le_card
    rw [Nat.zero_add]
    exact (total.trans (Nat.mul_le_mul_right extra count)).trans (Nat.le_add_left ..)) js nd
  have child := paid js nd
  have ret := cost js nd covered
  change t+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js G+
    (19*(149*(m*142080)*(intervalSplitTapes+5)+7)+13) at ret
  dsimp only [extra,intervalSplitTapes] at *
  omega

/-- In MOVE coordinates the merged result is the transpose of the full
serialized payload. All observed tape sets share one cleanup budget. -/
theorem recursiveMoveTranspose {P U : Type} {T Q : ℕ}
    (bank : Fin (intervalSplitTapes+1) ↪ Fin T) (tmp buf : Fin T)
    (tmpOff : ∀ i, bank i ≠ tmp) (bufOff : ∀ i, bank i ≠ buf) (distinct : tmp ≠ buf)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (dst : Fin (142081+2) ↪ Fin T) (apart : ∀ j i, bank (moveReturnPorts j) ≠ childReturnFan dst i) :
    let fan := (withHelperPort (intervalOwners 142080)).trans bank
    ∃ pack unpack : Pr P T Q prime U, ∀ (host : P → Pr P T Q prime U) (entry : P)
      (atom W price : ℕ) seed,
      let lane := packedDescriptor (64*atom) W
      let m := RecursiveInterchangeLayout.volume prime lane
      let wide := {lane with afterD := lane.afterD*142080}
      let size : m*142080 = RecursiveInterchangeLayout.volume prime wide := by
        simp [m,wide,RecursiveInterchangeLayout.volume,Nat.mul_assoc]
      PackedPieceHandoffWithCharge cleanupWeight m (packedChildOutput atom m) host (.call entry) fan dst seed price →
      0 < m → ∀ (x : Fin (RecursiveInterchangeLayout.volume prime wide) → ZMod 2) u (S : Stacks T prime),
      S.R (bank (Fin.succ 0)) = List.ofFn (fun i => SparseRoleCircuit.encode (x (i.cast size))) →
      (∀ i, S.L (bank i) = []) → (∀ i, i ≠ Fin.succ 0 → S.R (bank i) = []) →
      S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
      (∀ j, (∀ i, fan i ≠ bank j) → seed.L (bank j) = [] ∧ seed.R (bank j) = []) →
      (∀ j, (∀ i, bank i ≠ j) → S.L j = seed.L j ∧ S.R j = seed.R j) →
      ∃ z F n, Exec host ((pack.seq (.call entry)).seq unpack) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        RecordPayload (bank (Fin.succ 0)) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd wide.rows) x) F ∧
        CleanupBound S F n (price+1000000006*RecursiveInterchangeLayout.volume prime wide+12) := by
  intro fan
  obtain ⟨pack,unpack,run⟩ := recursiveMoveRows (P := P) (U := U) bank tmp buf tmpOff bufOff distinct
    capacity dst (moveReturnPorts.trans bank) apart
  refine ⟨pack,unpack,?_⟩
  intro host entry atom W price seed lane m wide size worker pos x u S source left free tl tr br unused stock
  obtain ⟨z,F,n,y,exec,user,act,out,bill⟩ := run host entry _ seed worker pos
    (fun i => x (i.cast size)) u S source left free tl tr br unused stock
  refine ⟨z,F,n,exec,user,packedMovePayload atom W _ F x y act out,?_⟩
  have charged := coverReturnCharge (S := S) (F := F) (t := n) (price := price+1000000000*(m*142080))
    (bound := 2*(m*142080)+4) (moveReturnPorts.trans bank) (fun i => by
      change cleanupWeight (S.L (bank _)) (S.R (bank _)) ≤ _
      rw [left]
      by_cases h : moveReturnPorts i = Fin.succ 0
      · rw [h,source]; simp [cleanupWeight]
      · simp [free _ h,cleanupWeight]) (fun js nd inc => by
        have h := bill js nd inc
        omega)
  rw [← size]
  convert charged using 1 <;> omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
