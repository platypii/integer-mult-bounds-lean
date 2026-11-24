module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandSupplier
public import IntegerMultBounds.MathlibTM2.M6.BitSeededSuspendedMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Install a recursive dispatch and its frame procedures on the same physical
bank. The wider program receives a framed call that packs the child, re-enters
this dispatch and returns the payload before restoring the saved tapes. -/
theorem installRecursiveFrame {T Q k : ℕ} {P U : Type} (ports : Fin k ↪ Fin T) (cmp : Fin 10 ↪ Fin T) :
    let Label := (Fin k × Bool) ⊕ Option P
    let Prog := Pr Label T Q prime U
    ∀ (pack unpack band : Prog) (wide : Prog → Prog) (workers : P → Prog),
    let dispatch : Label := .inr none
    let child := (pack.seq (.call dispatch)).seq unpack
    let slots := frameSlots ports
    ∃ (host : Label → Prog) (framed : Prog),
      host dispatch = recursiveBandDispatch cmp (wide framed) band ∧
      (∀ p, host (.inr (some p)) = workers p) ∧
      ∀ (payload : Fin T), payload ∉ slots → ∀ (v : HS T Q prime U) (S : Stacks T prime)
        {N : ℕ} (y : Fin N → ZMod 2) (price : ℕ) (keep : Fin T → Prop),
        (∀ u : HS T Q prime U, ∃ a F m, Exec host child (mk u (clearSlots slots S)) m (mk a F) ∧
          a.user = u.user ∧ CleanupBound (clearSlots slots S) F m price ∧
          RecordPayload payload (fun _ => blank) 0 y F ∧
          ∀ j, keep j → j ∉ slots → F.L j = S.L j ∧ F.R j = S.R j) →
        ∃ z F n, Exec host framed (mk v S) n (mk z F) ∧ z.user = v.user ∧
          CleanupBound S F n (price+4*slots.length+1+
            (prime+8)*(slots.map (fun j => (S.L j).length+(S.R j).length+2)).sum) ∧
          RecordPayload payload (fun _ => blank) 0 y F ∧
          ∀ j, j ∈ slots ∨ keep j → F.L j = S.L j ∧ F.R j = S.R j := by
  intro Label Prog pack unpack band wide workers dispatch child slots
  let cleared := child.seq (clearWorkTapes slots)
  let framed := bankEntry cleared k le_rfl
  let work := fun p => Option.elim p (recursiveBandDispatch cmp (wide framed) band) workers
  let host := bankTable ports cleared work
  have chain : SuspendedBank host cleared slots framed := by
    simpa [slots,frameSlots,host,List.map_reverse,framed] using bankTable_installed ports cleared work k le_rfl
  have nd : slots.Nodup := by simpa [slots,frameSlots] using (List.nodup_finRange _).map ports.injective
  exact ⟨host,framed,rfl,fun _ => rfl,fun payload external v S _ y price keep =>
    suspendedMove_run host child framed slots nd chain payload external v S y price keep⟩

/-- At a seeded parent entry with the physical splitter’s counter bound, the entire
save/erase/restore tariff is linear in the packed volume. -/
theorem packedFrameTariff {Config : Type} {h k T : ℕ} {headers : Config → Fin h → List (Fin (prime+4))}
    {cells : Config → ℕ} {seed : Config → Stacks k prime} (load : LoadsPackedSeed headers cells seed)
    (ports : Fin k ↪ Fin T) (fan : Fin (142081+2) ↪ Fin k) :
    ∃ C : ℕ, ∀ c, 0 < cells c → ∀ (x : Fin 142081 → Fin (cells c) → ZMod 2) (S : Stacks T prime),
      ParentStageWords (fun i => ports (fan (i.castAdd 2))) (fan.trans ports) (cells c) x S →
      (∀ j, (∀ i, fan i ≠ j) → S.L (ports j) = (seed c).L j ∧ S.R (ports j) = (seed c).R j) →
      (∀ i : Fin 2, (S.L (ports (fan (i.natAdd 142081)))).length+
          (S.R (ports (fan (i.natAdd 142081)))).length ≤ 301*(cells c*142080)+2) →
      let slots := frameSlots ports
      4*slots.length+1+(prime+8)*(slots.map (fun j => (S.L j).length+(S.R j).length+2)).sum ≤ C*cells c := by
  obtain ⟨rate,bound⟩ := load.parentFrameCost ports fan
  let base := 2*k+284162+8
  refine ⟨4*k+1+(prime+8)*(rate+142081+2*(301*142080)+base),?_⟩
  intro c pos x S words privateAt controls slots
  have saved := bound c (cells c) x S words privateAt
  dsimp only at saved
  rw [Fin.sum_univ_two] at saved
  have left := controls 0
  have right := controls 1
  have mass : (slots.map (fun j => (S.L j).length+(S.R j).length+2)).sum ≤ (rate+142081+2*(301*142080)+base)*cells c := by
    have fixed := Nat.le_mul_of_pos_right base pos
    dsimp only [slots]
    rw [Nat.add_mul _ base,Nat.add_mul _ (2*(301*142080)),Nat.add_mul rate]
    dsimp only [base] at fixed ⊢
    omega
  have length : slots.length = k := by simp [slots,frameSlots]
  rw [length,Nat.add_mul (4*k+1),Nat.mul_assoc (prime+8)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) (Nat.mul_le_mul_left _ mass)

/-- Execute the MOVE row splitter on a seeded bank. Its resulting packed
state is ready for a recursive entry, and saving the whole bank at that point
costs at most a fixed multiple of the lane volume. -/
theorem recursiveMoveSplit {P U Config : Type} {T Q h : ℕ} (body : P → Pr P T Q prime U)
    (bank : Fin (intervalSplitTapes+1) ↪ Fin T) (tmp buf : Fin T)
    (tmpOff : ∀ i, bank i ≠ tmp) (bufOff : ∀ i, bank i ≠ buf) (distinct : tmp ≠ buf)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    {headers : Config → Fin h → List (Fin (prime+4))} {cells : Config → ℕ} {seed : Config → Stacks T prime}
    (load : LoadsPackedSeed headers cells seed) :
    let fan := (withHelperPort (intervalOwners 142080)).trans bank
    let slots := frameSlots (Function.Embedding.refl (Fin T))
    ∃ code C, ∀ c, let m := cells c
      0 < m → ∀ (x : Fin (m*142080) → ZMod 2) u (S : Stacks T prime),
      S.R (bank (Fin.succ 0)) = List.ofFn (fun i => SparseRoleCircuit.encode (x i)) →
      (∀ i, S.L (bank i) = []) → (∀ i, i ≠ Fin.succ 0 → S.R (bank i) = []) →
      S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
      (∀ j, (∀ i, fan i ≠ bank j) → (seed c).L (bank j) = [] ∧ (seed c).R (bank j) = []) →
      (∀ j, (∀ i, bank i ≠ j) → S.L j = (seed c).L j ∧ S.R j = (seed c).R j) →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        ParentStageWords (fun i => fan (i.castAdd 2)) fan m
          (Fin.lastCases (fun _ => 0) (fun row i => x (finProdFinEquiv (i,row)))) F ∧
        (∀ j, (∀ i, fan i ≠ j) → F.L j = (seed c).L j ∧ F.R j = (seed c).R j) ∧
        n+4*slots.length+1+(prime+8)*(slots.map (fun j => (F.L j).length+(F.R j).length+2)).sum ≤ C*m := by
  intro fan slots
  obtain ⟨code,split⟩ := exactSplitEntry body bank tmp buf tmpOff bufOff distinct capacity
  obtain ⟨rate,tariff⟩ := packedFrameTariff load (Function.Embedding.refl (Fin T)) fan
  let setup := (149*(intervalSplitTapes+5)+5)*142080+26+
    142081*(12+19+4*(301*142080+2))+3*(4*(301*142080+2)+4)
  refine ⟨code,setup+rate,?_⟩
  intro c m pos x u S source left empty tl tr br unused stock
  obtain ⟨z,F,n,exec,user,steps,words,fresh,space,frame⟩ := split pos x u S source left empty tl tr br
  have privateAt j (off : ∀ i, fan i ≠ j) : F.L j = (seed c).L j ∧ F.R j = (seed c).R j := by
    by_cases hit : ∃ i, bank i = j
    · obtain ⟨i,rfl⟩ := hit
      exact ⟨(fresh i off).1.trans (unused i off).1.symm,(fresh i off).2.trans (unused i off).2.symm⟩
    · have away := fun i eq => hit ⟨i,eq⟩
      exact ⟨(frame j away).1.trans (stock j away).1,(frame j away).2.trans (stock j away).2⟩
  have paid := tariff c pos _ F words privateAt
    (fun i => space ((withHelperPort (intervalOwners 142080)) (i.natAdd 142081)))
  refine ⟨z,F,n,exec,user,words,privateAt,?_⟩
  change _ ≤ rate*m at paid
  rw [Nat.add_mul setup rate]
  dsimp only [setup,intervalSplitTapes,slots,m] at *
  omega

/-- On a loaded parent bank the framed call charges the child once and has
one additional coefficient independent of the dimensions and depth. -/
theorem installSeededRecursiveFrame {T Q k h : ℕ} {Config P U : Type} {headers : Config → Fin h → List (Fin (prime+4))}
    {cells : Config → ℕ} {seed : Config → Stacks k prime} (load : LoadsPackedSeed headers cells seed)
    (fan : Fin (142081+2) ↪ Fin k) (ports : Fin k ↪ Fin T) (cmp : Fin 10 ↪ Fin T) :
    let Label := (Fin k × Bool) ⊕ Option P
    let Prog := Pr Label T Q prime U
    ∀ (pack unpack band : Prog) (wide : Prog → Prog) (workers : P → Prog),
    let dispatch : Label := .inr none
    let child := (pack.seq (.call dispatch)).seq unpack
    let slots := frameSlots ports
    ∃ (host : Label → Prog) (framed : Prog) (C : ℕ),
      host dispatch = recursiveBandDispatch cmp (wide framed) band ∧
      (∀ p, host (.inr (some p)) = workers p) ∧
      ∀ c, 0 < cells c → ∀ (x : Fin 142081 → Fin (cells c) → ZMod 2), ∀ (payload : Fin T), payload ∉ slots → ∀ (v : HS T Q prime U) (S : Stacks T prime)
        {N : ℕ} (y : Fin N → ZMod 2) (price : ℕ) (keep : Fin T → Prop),
        ParentStageWords (fun i => ports (fan (i.castAdd 2))) (fan.trans ports) (cells c) x S →
        (∀ j, (∀ i, fan i ≠ j) → S.L (ports j) = (seed c).L j ∧ S.R (ports j) = (seed c).R j) →
        (∀ i : Fin 2, (S.L (ports (fan (i.natAdd 142081)))).length+
          (S.R (ports (fan (i.natAdd 142081)))).length ≤ 301*(cells c*142080)+2) →
        (∀ u : HS T Q prime U, ∃ a F m, Exec host child (mk u (clearSlots slots S)) m (mk a F) ∧
          a.user = u.user ∧ CleanupBound (clearSlots slots S) F m price ∧
          RecordPayload payload (fun _ => blank) 0 y F ∧
          ∀ j, keep j → j ∉ slots → F.L j = S.L j ∧ F.R j = S.R j) →
        ∃ z F n, Exec host framed (mk v S) n (mk z F) ∧ z.user = v.user ∧
          CleanupBound S F n (price+C*cells c) ∧
          RecordPayload payload (fun _ => blank) 0 y F ∧
          ∀ j, j ∈ slots ∨ keep j → F.L j = S.L j ∧ F.R j = S.R j := by
  intro Label Prog pack unpack band wide workers dispatch child slots
  obtain ⟨host,framed,installed,labels,run⟩ := installRecursiveFrame ports cmp pack unpack band wide workers
  obtain ⟨C,bound⟩ := packedFrameTariff load ports fan
  refine ⟨host,framed,C,installed,labels,?_⟩
  intro c pos x payload outside v S N y price keep words privateAt controls worker
  obtain ⟨z,F,n,exec,user,paid,out,restored⟩ := run payload outside v S y price keep worker
  refine ⟨z,F,n,exec,user,?_,out,restored⟩
  intro js nd
  have bill := paid js nd
  have mass := bound c pos x S words privateAt controls
  change _ ≤ C*cells c at mass
  dsimp only [slots] at *
  omega

/-- Compose the two conversions with a recursive call on the cleared bank.
The return conversion sees both the prepared child state and its result. -/
theorem recursiveFrameChild {T Q : ℕ} {P U : Type} (host : P → Pr P T Q prime U) (entry : P)
    (pack unpack : Pr P T Q prime U) (ready : Stacks T prime → Prop)
    (result : Stacks T prime → Stacks T prime → Prop) (post : Stacks T prime → Prop)
    (packCost childCost unpackCost : ℕ) (S : Stacks T prime)
    (prepare : ∀ u, ∃ v D n, Exec host pack (mk u S) n (mk v D) ∧ v.user = u.user ∧
      CleanupBound S D n packCost ∧ ready D)
    (child : ∀ v D, ready D → ∃ z F n, Exec host (.call entry) (mk v D) n (mk z F) ∧
      z.user = v.user ∧ CleanupBound D F n childCost ∧ result D F)
    (finish : ∀ D F, ready D → result D F → ∀ z, ∃ a G n, Exec host unpack (mk z F) n (mk a G) ∧
      a.user = z.user ∧ CleanupBound F G n unpackCost ∧ post G) :
    ∀ u, ∃ a G n, Exec host ((pack.seq (.call entry)).seq unpack) (mk u S) n (mk a G) ∧
      a.user = u.user ∧ CleanupBound S G n (packCost+childCost+unpackCost) ∧ post G := by
  intro u
  obtain ⟨v,D,l,first,same,setup,prepared⟩ := prepare u
  obtain ⟨z,F,m,run,user,cost,out⟩ := child v D prepared
  obtain ⟨a,G,n,last,returned,cleanup,done⟩ := finish D F prepared out z
  exact ⟨a,G,_,(first.seq run).seq last,returned.trans (user.trans same),(setup.seq cost).seq cleanup,done⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
