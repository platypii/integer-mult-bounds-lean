module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopyConversion

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Execute the scalar prefix, installed basis conversion and scalar suffix at one phase position. -/
theorem installedScalarMoveBlock {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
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
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    let H := (T+N)+10
    let worker := fun j => embProg place id (host j)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let table := fun j => embProg share id (worker j)
    ∀ j : Fin (selectedPhaseSchedule afterCopy).1.length,
    let spec := basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
    let src := (scheduledRecordPorts ports) 24
    ∃ (A B' : List (FlatCoordinateSchedule.Op 16)) (L : ℕ) (embed : Fin (B+H) ↪ Fin L)
      (fan : Fin (142081+2) ↪ Fin L) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L),
    let helper := spec.owner stage phase
    embed src = fan (helper.castAdd 2) ∧
    (∀ k, k ≠ src → ∀ j, fan j ≠ embed k) ∧
    (∀ k, k ≠ segmentSource A → ∀ j, fan j ≠ a k) ∧
    (∀ k, k ≠ segmentSource B' → ∀ j, fan j ≠ b k) ∧ CopyBasisSeedLayout embed fan A B' a b ∧ (
    ∃ (code : Pr Label L Q prime U) (setup swaps rate basisRate : ℕ),
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let i := spec.child stage phase
      p.cutoff < (scheduledChild prime p.node i).width →
      (4096*p.cutoff < 49*((spec.hi-spec.lo)*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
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
      ∀ record dest q initial (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks L prime) (seed : Stacks (B+H) prime),
        (∀ k, k ≠ src → S.L (embed k) = seed.L k ∧ S.R (embed k) = seed.R k) →
        ready record dest q initial seed → clean seed → valid (embStk share seed) →
        HelperFan fan x S → work A a S → work B' b S →
        ∃ z F n, Exec (fun j => embProg embed id (table j)) code (mk u S) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound S F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
            3*cleanupWeight (S.L (embed src)) (S.R (embed src))+basisRate*V+390) ∧
          HelperFan fan (selectedMoveOutput (w := p.w+1) (W := W) stage phase afterCopy j x) F) := by
  classical
  obtain ⟨core,build⟩ := installedBasisInterval (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  choose need wrap using fun j => scalarAroundBasisInterval stage phase afterCopy j
  refine ⟨max core (Finset.univ.sup need),?_⟩
  intro Q room
  obtain ⟨N,P,D,R,install⟩ := build ((le_max_left ..).trans room)
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  obtain ⟨dst,host,labels,closure,make⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  refine ⟨dst,host,labels,closure,?_⟩
  intro H worker ports owner share table j spec src
  obtain ⟨A,B',L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,mid,setup,swaps,rate,basisRate,run⟩ :=
    make stage phase (.inr (selectedPhaseIndex afterCopy j))
  have capacity := (Finset.le_sup (f := need) (Finset.mem_univ j)).trans ((le_max_right ..).trans room)
  obtain ⟨code,scalarRate,execute⟩ := wrap j capacity fan (fun k => embProg embed id (table k)) mid
  refine ⟨A,B',L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,code,setup,swaps,rate,basisRate+scalarRate,?_⟩
  intro p pos rows label off i active recur valid W M inst ready clean price V work record dest q initial x u S seed saved words vacant privateReady live pre post
  let bill := price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+basisRate*V+390
  have positive : 0 < V := by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
      (Nat.mul_pos p.idlePositive (by decide))
  let target := fan ((ownerTape stage phase.1 phase.2 (paidRegister (selectedPhaseIndex afterCopy j).val)).castAdd 2)
  have atOwner : embed src = target := shared
  obtain ⟨z,F,n,exec,user,paid,out⟩ := execute (p.w+1) W x u S bill positive live (by
    intro v E start frame
    have same k (ne : k ≠ src) := frame _ (privateBank k ne)
    have before l (ne : l ≠ segmentSource A) := frame _ (privateA l ne)
    have after l (ne : l ≠ segmentSource B') := frame _ (privateB l ne)
    obtain ⟨q,G,m,y,h,sameUser,cost,result,action⟩ := run p pos rows label off active recur record dest q initial _ v E seed
      (fun k ne => ⟨(same k ne).1.trans (saved k ne).1,(same k ne).2.trans (saved k ne).2⟩)
      words vacant privateReady start (fun l ne h => by rw [(before l ne).1,(before l ne).2]; exact pre l ne h)
      (fun l ne h => by rw [(after l ne).1,(after l ne).2]; exact post l ne h)
    refine ⟨q,G,m,y,h,sameUser,?_,result,action⟩
    intro js nd
    apply (cost js nd).trans
    apply Nat.add_le_add_left
    change price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+3*cleanupWeight (E.L (embed src)) (E.R (embed src))+basisRate*V+390 ≤
      bill+3*cleanupWeight (E.L target) (E.R target)
    rw [← atOwner]
    dsimp only [bill]
    omega)
  refine ⟨z,F,n,exec,user,?_,out⟩
  intro js nd
  apply (paid js nd).trans
  apply Nat.add_le_add_left
  change bill+3*cleanupWeight (S.L target) (S.R target)+scalarRate*V ≤ _
  rw [← atOwner,Nat.add_mul basisRate scalarRate V]
  dsimp only [bill]
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
