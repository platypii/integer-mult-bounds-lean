module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopyConversion
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Run a complete installed COPY window, including source load, target updates and helper erasure. -/
theorem installedCopyFanout {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ),
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let payload := caller source
    let tmp := caller temp
    let buf := caller buffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let place := Fin.castAddEmb 10 (n := T+N)
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    rowSwapBlock.states ≤ Q →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (childDst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      childDst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    let H := (T+N)+10
    let worker := fun j => embProg place id (host j)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let table := fun j => embProg share id (worker j)
    ∀ stage phase (j : Fin Copy.lifecycles.length),
    let life := Copy.lifecycles[j.val]
    ∃ (A B' : List (FlatCoordinateSchedule.Op 16)) (L : ℕ) (embed : Fin (B+H) ↪ Fin L)
      (fan : Fin (142081+2) ↪ Fin L) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L),
    embed ((scheduledRecordPorts ports) 24) = fan ((Fin.last 142080).castAdd 2) ∧
    (∀ k, k ≠ (scheduledRecordPorts ports) 24 → ∀ i, fan i ≠ embed k) ∧
    CopyBasisSeedLayout embed fan A B' a b ∧ (
    let ext := Fin.castAddEmb 2 (n := L)
    let full := fan.trans ext
    let helper := Fin.last 142080
    ∃ (code : Pr Label (L+2) Q prime U) (setup swaps rate basisRate : ℕ),
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let i := copyChildPosition (stage,phase,j)
      p.cutoff < (scheduledChild prime p.node i).width →
      (4096*p.cutoff < 49*(7*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          childDst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p i) →
      let valid := fun S : Stacks H prime =>
        MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
      let W := p.stageWidth
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := 16)
        (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
      let clean := fun S : Stacks (B+H) prime => ∀ k : Fin B, 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
      let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2
      let V := M^16*W
      let work := fun stages (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin L)
        (S : Stacks L prime) => ∀ i, i ≠ segmentSource stages → ∀ h,
          (phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).tape i h =
            readAt blank (S.L (ports i)) (S.R (ports i))
              (h-(phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).head i)
      ∀ record dest q initial (x : Fin 142081 → Fin V → ZMod 2) u initialStacks (prepared : Stacks (L+2) prime),
        let S := embStk ext prepared
        let seed := embStk embed S
        (∀ j : Fin 2, prepared.L (j.natAdd L) = [] ∧ prepared.R (j.natAdd L) = []) →
        ready record dest q initial seed → clean seed → valid (embStk share seed) →
        work A a S → work B' b S → HelperFan full x initialStacks →
        (∀ k, (∀ j, full j ≠ k) → initialStacks.L k = prepared.L k ∧ initialStacks.R k = prepared.R k) →
        cleanupWeight (initialStacks.L (full (helper.castAdd 2))) (initialStacks.R (full (helper.castAdd 2))) ≤ 2*V+4 →
        let loadCost := 75*V*142088+6
        let localCost := 76*(life.targets.length+2)*V*142088+12
        ∃ z F n out, Exec (fun j => embProg ext id (embProg embed id (table j))) code (mk u initialStacks) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound initialStacks F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
            basisRate*V+390+39*loadCost+13*localCost+22*V+35) ∧
          HelperFan full out F ∧ cleanupWeight (F.L (full (helper.castAdd 2))) (F.R (full (helper.castAdd 2))) = 2*V+4 ∧
          (∀ j : Fin 2, F.L (j.natAdd L) = [] ∧ F.R (j.natAdd L) = []) ∧ CopyFanoutEffect stage phase.1 phase.2 life (List.getElem_mem ..)
            (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x out) := by
  obtain ⟨states,build⟩ := installedBasisInterval (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  classical
  let I := Fin 9 × (Fin 32 × Fin 5) × Fin Copy.lifecycles.length
  choose loadStates finishStates load finish fanout using fun i : I =>
    copyFanoutWithLoadBound i.1 i.2.1.1 i.2.1.2 Copy.lifecycles[i.2.2.val] (List.getElem_mem ..)
  let need := fun i : I => max (loadStates i) (finishStates i)
  refine ⟨max states (Finset.univ.sup need),?_⟩
  intro Q enough
  obtain ⟨room,allFit⟩ := max_le_iff.mp enough
  obtain ⟨N,P,D,R,install⟩ := build room
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  obtain ⟨childDst,host,labels,closure,make⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  refine ⟨childDst,host,labels,closure,?_⟩
  intro H worker ports owner share table stage phase j life
  let src := (scheduledRecordPorts ports) 24
  obtain ⟨A,B',L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,wrap⟩ := make stage phase (.inl j)
  let ix : I := (stage,phase,j)
  have fits : need ix ≤ Q := (Finset.le_sup (f := need) (Finset.mem_univ ix)).trans allFit
  obtain ⟨left,right⟩ := max_le_iff.mp fits
  refine ⟨A,B',L,embed,fan,a,b,shared,privateBank,seeds,?_⟩
  intro ext full helper
  obtain ⟨convert,setup,swaps,rate,basisRate,run⟩ := wrap
  let window := (embProg fan Empty.elim (foreign (liftQ (load ix) left))).seq
    (convert.seq (embProg fan Empty.elim (foreign (liftQ (finish ix) right))))
  let hsrc := fan (helper.castAdd 2)
  refine ⟨(embProg ext id window).seq (compactOwner (ext hsrc) ((0 : Fin 2).natAdd L) ((1 : Fin 2).natAdd L)),setup,swaps,rate,basisRate,?_⟩
  intro p pos rows label headers i active recurse valid W M inst ready clean price V work record dest head initial x u initialStacks prepared seeded seed preparedEmpty stored free privateReady pre post live samePrivate compact loadCost localCost
  let S := embStk ext initialStacks
  have privatePort k (outside : ∀ j, fan j ≠ k) : S.L k = seeded.L k ∧ S.R k = seeded.R k :=
    samePrivate _ (fun j => ext.injective.ne (outside j))
  have empty (j : Fin 2) : initialStacks.L (j.natAdd L) = [] ∧ initialStacks.R (j.natAdd L) = [] := by
    obtain ⟨l,r⟩ := samePrivate (j.natAdd L) (fun h eq => by
      have e := congrArg Fin.val eq
      change (fan h).val = L+j.val at e
      omega)
    exact ⟨l.trans (preparedEmpty j).1,r.trans (preparedEmpty j).2⟩
  have initialBound : cleanupWeight (S.L (embed src)) (S.R (embed src)) ≤ 2*V+4 := by
    rw [shared]
    exact compact
  let core := price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)
  let budget := core+3*cleanupWeight (S.L (embed src)) (S.R (embed src))+basisRate*V+390+39*loadCost
  have positive : 0 < V := by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  obtain ⟨z,F,n,exec,paid,user,out,_⟩ := fanout ix fan [] (by simp) left right (fun j => embProg embed id (table j)) convert budget true
    (fun _ => False) x (Nat.pos_of_mul_pos_left positive) (embDn ext u) S live (by as_aux_lemma =>
      intro v E loaded frame growth
      have fromSeed k (outside : ∀ j, fan j ≠ k) :=
        And.intro ((frame k outside).1.trans (privatePort k outside).1)
          ((frame k outside).2.trans (privatePort k outside).2)
      have bankOK k (ne : k ≠ src) := fromSeed _ (privateBank k ne)
      have before : work A a E := by
        intro k ne h
        obtain ⟨l,r⟩ := fromSeed _ (privateA k ne)
        rw [l,r]
        exact pre k ne h
      have after : work B' b E := by
        intro k ne h
        obtain ⟨l,r⟩ := fromSeed _ (privateB k ne)
        rw [l,r]
        exact post k ne h
      obtain ⟨y,G,m,word,runW,same,cost,represented,read⟩ := run p pos rows label headers active recurse
        record dest head initial _ v E seed bankOK stored free privateReady loaded before after
      refine ⟨y,G,m,word,runW,?_,same,by simpa only [basisOccurrence,HelperFan,Function.update_idem] using represented,
        by simpa only [basisOccurrence,Function.update_self] using read,fun _ h => h.elim⟩
      have loadBill := growth [embed src] (by simp)
      change 0+(cleanupWeight (E.L (embed src)) (E.R (embed src))+0) ≤
        (cleanupWeight (S.L (embed src)) (S.R (embed src))+0)+13*((14*V+14*(FlatCoordinateSchedule.bits V).length+33)*142088+6) at loadBill
      have width := FlatCoordinateDimensions.bits_length_le_twice (Nat.le_refl V) positive
      change CleanupBound E G (m+0) (budget+0)
      intro js nd
      apply (cost js nd).trans
      apply Nat.add_le_add_left
      change core+3*cleanupWeight (E.L (embed src)) (E.R (embed src))+basisRate*V+390 ≤ budget+0
      dsimp only [budget,loadCost]
      omega)
  let fee := core+basisRate*V+390+39*loadCost+13*localCost
  obtain ⟨v,G,m,runC,same,bill,liveC,stock,fresh⟩ := compactCopyFanout
    (fun j => embProg embed id (table j)) window fan helper u initialStacks fee _ empty (by
      refine ⟨z,F,n,exec,user,?_,out⟩
      have cost : CleanupBound S F n (budget+13*localCost) := by
        simpa only [workerCost,nativePrice,ite_true,List.isEmpty_nil,tapeCharge,List.map_nil,List.sum_nil,Nat.add_zero] using paid
      intro js nd
      apply (cost js nd).trans
      apply Nat.add_le_add_left
      change budget+13*localCost ≤ fee+3*cleanupWeight (S.L hsrc) (S.R hsrc)
      rw [show hsrc = embed src from shared.symm]
      dsimp only [budget,fee]
      exact le_of_eq (by ac_rfl))
  refine ⟨v,G,m,_,runC,same,?_,liveC,stock,fresh,copyFanout_effect stage phase.1 phase.2 life
    (List.getElem_mem ..) (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x⟩
  intro js nd
  apply (bill js nd).trans
  apply Nat.add_le_add_left
  change fee+4*cleanupWeight (S.L hsrc) (S.R hsrc)+14*V+19 ≤ _
  rw [show hsrc = embed src from shared.symm]
  change fee+4*cleanupWeight (S.L (embed src)) (S.R (embed src))+14*V+19 ≤ fee+22*V+35
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
