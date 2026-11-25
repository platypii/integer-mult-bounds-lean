module

public import IntegerMultBounds.MathlibTM2.M6.BitWideNodeEndpoint
public import IntegerMultBounds.MathlibTM2.M6.BitWideHeaderBranch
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
    ∃ (H : ℕ) (F : Type) (fan out : Fin (142081+2) ↪ Fin H)
      (minWide : ℝ), ∀ {B : ℕ} (incoming : Fin (142081+2) ↪ Fin B) (headers : Fin 12 → Fin B),
      let size := H+(12+(80+273))
      let work := Fin.castAddEmb (12+(80+273)) (n := H)
      let callerBank := Fin.castAddEmb size (n := B)
      let privateBank := Fin.natAddEmb B (m := size)
      ∃ place : Fin size ↪ Fin (B+size), (∀ i, place (work (fan i)) = callerBank (incoming i)) ∧
      (∀ i : Fin 142081, place (work (out (i.castAdd 2))) = privateBank (work (out (i.castAdd 2)))) ∧
      (∀ j : Fin 2, place (work (out (j.natAdd 142081))) = callerBank (incoming (j.natAdd 142081))) ∧
      ∀ {A : Type}, let L := Option (Option F ⊕ A)
      let Proc := Pr L (B+size) Q prime U
      ∀ (cmp : Fin 10 ↪ Fin (B+size)) (band : Proc) (procedures : A → Proc),
      ∃ (outer : L → Proc) (branch : Proc),
        outer none = recursiveBandDispatch cmp branch band ∧
        (∀ a, outer (some (.inr a)) = procedures a) ∧
        ∀ D R : ℝ, max minLocal minWide ≤ D → minLeaf ≤ R →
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
        HeaderRowRun outer branch (incoming.trans callerBank) ((out.trans work).trans place)
          (callerBank ∘ headers) cmp (Set.range privateBank) p
          (⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊+
            ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i)) := by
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
  refine ⟨_,F,fan.trans place,returnedFan fan,max 0 C+(((133*142080+65+142)+entry+21 : ℕ) : ℝ)+1,?_⟩
  intro B incoming headers size work callerBank privateBank
  obtain ⟨loc,shared,privateAt,save,compile⟩ := wideHeaderBranch (U := U) (Q := Q) (fan.trans place) (returnedFan fan) incoming headers
  refine ⟨loc,shared,?_,?_,?_⟩
  · intro i
    apply privateAt
    intro j eq
    have h := work.injective eq
    rw [returnedFan_owner] at h
    exact nomatch (Fintype.equivFin _).injective h
  · intro j
    rw [returnedFan_counter]
    exact shared _
  intro A L Proc cmp band procedures
  let label (f : F) : L := some (.inl (some f))
  let proc : L := some (.inl none)
  let branch : Proc := (stateMapProg id id Empty.elim save).seq (.call proc)
  let outer : L → Proc
    | none => recursiveBandDispatch cmp branch band
    | some (.inl none) => embProg loc label worker
    | some (.inl (some f)) => embProg loc label (embProg work id (embProg place id (machine f)))
    | some (.inr a) => procedures a
  have load := compile outer proc
  refine ⟨outer,branch,rfl,fun _ => rfl,?_⟩
  intro D R enough leafRoom
  obtain ⟨localRoom,wideRoom⟩ := max_le_iff.mp enough
  refine ⟨(rates D R localRoom leafRoom).1,?_⟩
  intro p pos rows align off wide children fuel
  let childSum := ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i)
  let price := entry*p.cells+(cost p+childSum+(142081*(10*p.cells+10)+1))+2
  have limit := wideRecordPrice_le p ((133*142080+65+142)+entry) (cost p) childSum C D (bound p) wideRoom
  have loaded := load p price
  suffices call : _ by
    have branchRun := loaded call cmp
    intro x u S vacant rows words clock cutWord clear
    obtain ⟨z,F,n,exec,same,paid,out⟩ := branchRun x u S vacant rows words clock cutWord clear
    refine ⟨z,F,n,exec,same,fun js nd => ?_,out⟩
    have charge := paid js nd
    dsimp only [price] at charge
    rw [Nat.add_mul] at limit
    omega
  intro x u S words saved vacant fresh
  apply callPlacedRows (label := label) loc ((returnedFan fan).trans work) (fun _ => rfl) rfl u S _ (packedChildOutput (p.w+1) p.cells x)
  apply enter p (cost p+childSum+(142081*(10*p.cells+10)+1)) (packedChildOutput (p.w+1) p.cells) ?_ x
    (embDn loc u) (embStk loc S) (words.next loc _ (fun _ => rfl) (fun _ => rfl)) saved vacant fresh
  intro x u S words ready loaded free
  let time := fun i : ℕ => if h : i < nodeChildren5.length then
    cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node ⟨i,h⟩) else 0
  have exec := run D R localRoom leafRoom p pos rows align off wide (fun _ _ _ _ _ => children _) (fun _ _ _ => children _)
  have result := pack p _ ready _ exec
  have bill : (nodeProgram.map (wideChildBill time)).sum =
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i) := by
    rw [wideChildBill_sum]
    exact Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)
  dsimp only [childSum]
  rw [← bill]
  exact result x u S words (wideWorkerSeed_loaded fan parent src p S loaded free)

end IntegerMultBounds.MathlibTM2.M6.BitNode
