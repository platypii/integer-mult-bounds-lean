module

public import IntegerMultBounds.MathlibTM2.M6.BitWideNodeEndpoint
public import IntegerMultBounds.MathlibTM2.M6.BitWideRecordEntry
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedNodeNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

theorem installedWideNode {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (minLocal minLeaf : ℝ),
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
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    ∃ (H : ℕ) (F : Type) (machine : F → Pr F (H+(12+(80+273))) Q prime U)
      (program : Pr F (H+(12+(80+273))) Q prime U) (fan out : Fin (142081+2) ↪ Fin H)
      (minWide : ℝ), ∀ D R : ℝ, max minLocal minWide ≤ D → minLeaf ≤ R →
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
      ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) →
        (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) → 64*p.cutoff < 49*(p.w+1) →
        (∀ i, ScheduledChildCall (HeaderRowRun host (.call none)
          (((withHelperPort (intervalOwners 142080)).trans split).trans caller) dst
          (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) D R p i) →
        let fuel := p.depth-(p.path.length+1)
        let work := Fin.castAddEmb (12+(80+273)) (n := H)
        let extra := Fin.natAddEmb H (m := 12+(80+273))
        let record := (Fin.castAddEmb (80+273) (n := 12)).trans extra
        let archive := (Fin.natAddEmb 12 (m := 80+273)).trans extra
        ∀ {A : Type} {Z : ℕ} (place : Fin (H+(12+(80+273))) ↪ Fin Z) (label : F → A)
          (outer : A → Pr A Z Q prime U) (entry : A),
          (∀ f, outer (label f) = embProg place label (machine f)) → outer entry = embProg place label program →
          ∀ x u S, ParentStageWords (fun i => place (work (fan (i.castAdd 2)))) ((fan.trans work).trans place) p.cells x S →
          (∀ i, S.R (place (record i)) = nodeSeedWords p i) → (∀ i, S.L (place (archive i)) = [] ∧ S.R (place (archive i)) = []) →
          (∀ j, (∀ i, fan i ≠ j) → S.L (place (work j)) = [] ∧ S.R (place (work j)) = []) →
          ∃ z F' steps y, Exec outer (.call entry) (mk u S) steps (mk z F') ∧
            CleanupBound S F' steps (⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊+
              ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i)) ∧
            z.user = u.user ∧ ParentStageWords (fun i => place (work (out (i.castAdd 2)))) ((out.trans work).trans place) p.cells y F' ∧
            packedChildOutput (p.w+1) p.cells x y := by
  obtain ⟨states,build⟩ := installedWideStages (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  let need := max states (max wideNodeStates (max (q+q) (max rowSwapBlock.states columnCapacity)))
  refine ⟨max need ((fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)),?_⟩
  intro Q capacity
  have room : need ≤ Q := (le_max_left ..).trans capacity
  have rest := (le_max_right ..).trans (show need ≤ Q from room)
  have caps := (le_max_right ..).trans rest
  have sc := (le_max_right ..).trans caps
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build ((le_max_left ..).trans room)
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro caller regs fields count bank payload tmp buf r cut Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts wide workers
  obtain ⟨dst,host,labels,rates⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts ((le_max_left ..).trans caps)
    ((le_max_left ..).trans sc) ((le_max_right ..).trans sc) wide workers
  refine ⟨dst,host,labels,?_⟩
  obtain ⟨_,idle,active⟩ := rates minLocal minLeaf (le_refl _) (le_refl _)
  obtain ⟨H,fan,parent,src,F,machine,program,cost,⟨C,bound⟩,fs,ps,fp,run⟩ :=
    preparedWideNode blocks registers directory counters split source temp buffer minLocal minLeaf dst host active idle
      ((le_max_left ..).trans rest) unique sourceOff bankOff payloadBank
  obtain ⟨code,pack⟩ := packedWideNodeFromControls machine program fan parent src fp fs ps r fields cut count tmp buf
  let place := SweepFile.Exit.chart 0 H
  have nd : (parentMoveReset r fields cut count tmp buf).Nodup := by
    have mapped : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
        (registers 38) counters temp buffer).map caller = parentMoveReset r fields cut count tmp buf := by
      simp only [parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
      rfl
    exact mapped ▸ unique.map caller.injective
  obtain ⟨worker,entry,enter⟩ := runWideRecord (fun f => embProg place id (machine f)) code
    (fan.trans place) (returnedFan fan) (parent.trans place) (src.trans place)
    (fun i j => place.injective.ne (fp i j)) (fun i j => place.injective.ne (fs i j))
    (fun i j => place.injective.ne (ps i j)) r fields cut count tmp buf nd distinct ((le_max_right ..).trans capacity)
  refine ⟨_,F,fun f => embProg (Fin.castAddEmb (12+(80+273))) id (embProg place id (machine f)),worker,fan.trans place,returnedFan fan,max 0 C+((entry+21 : ℕ) : ℝ)+1,?_⟩
  intro D R enough leafRoom
  obtain ⟨localRoom,wideRoom⟩ := max_le_iff.mp enough
  refine ⟨(rates D R localRoom leafRoom).1,?_⟩
  intro p pos rows align off wide children fuel work extra record archive A Z loc label outer proc installed named x u S words saved vacant fresh
  apply Exists.elim (enter p (cost p+(∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i))+(142081*(10*p.cells+10)+1)) (packedChildOutput (p.w+1) p.cells) ?_ x (embDn loc u) (embStk loc S)
    (words.next loc _ (fun _ => rfl) (fun _ => rfl)) saved vacant fresh)
  · intro v h
    obtain ⟨B,n,y,ran,costed,same,out,act⟩ := h
    obtain ⟨z,G,lifted,_,user,view,frame⟩ := exec_emb loc.injective installed ran u rfl S rfl
    rw [← view] at costed out
    have limit := wideRecordPrice_le p entry (cost p) (∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i)) C D (bound p) wideRoom
    refine ⟨z,G,n+2,y,Exec.call (named ▸ lifted),?_,user.trans same,⟨out.left,out.right,out.controls⟩,act⟩
    intro js nd
    have charged := (costed.place loc frame) js nd
    omega
  intro x u S words ready loaded free
  let time := fun i : ℕ => if h : i < nodeChildren5.length then
    cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node ⟨i,h⟩) else 0
  have exec := run D R localRoom leafRoom p pos rows align off wide (fun _ _ _ _ _ => children _) (fun _ _ _ => children _)
  have result := pack p _ ready _ exec
  have bill : (nodeProgram.map (wideChildBill time)).sum =
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i) := by
    rw [wideChildBill_sum]
    exact Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)
  rw [← bill]
  exact result x u S words (wideWorkerSeed_loaded fan parent src p S loaded free)

end IntegerMultBounds.MathlibTM2.M6.BitNode
