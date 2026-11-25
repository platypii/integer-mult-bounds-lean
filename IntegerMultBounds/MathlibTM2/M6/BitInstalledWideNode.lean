module

public import IntegerMultBounds.MathlibTM2.M6.BitWideNodeEndpoint
public import IntegerMultBounds.MathlibTM2.M6.BitParentControlSeed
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
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R →
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    ∃ (H : ℕ) (F : Type) (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U)
      (src out : Fin (142081+2) ↪ Fin H) (initial : CutoffNodeInput → Stacks H prime)
      (cost : CutoffNodeInput → ℕ) (C : ℝ),
      (∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      ∀ p : CutoffNodeInput, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) →
        (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) → 64*p.cutoff < 49*(p.w+1) →
        (∀ i, ScheduledChildCall (HeaderRowRun host (.call none)
          (((withHelperPort (intervalOwners 142080)).trans split).trans caller) dst
          (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) D R p i) →
        let fuel := p.depth-(p.path.length+1)
        PackedPieceHandoffWithCharge cleanupWeight p.cells (packedChildOutput (p.w+1) p.cells)
          machine program src out (initial p)
          (cost p+(∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i))+
            (142081*(10*p.cells+10)+1)) := by
  obtain ⟨states,build⟩ := installedWideStages (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  let need := max states (max wideNodeStates (max (q+q) (max rowSwapBlock.states columnCapacity)))
  refine ⟨need,?_⟩
  intro Q room
  have rest := (le_max_right ..).trans (show need ≤ Q from room)
  have caps := (le_max_right ..).trans rest
  have sc := (le_max_right ..).trans caps
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build ((le_max_left ..).trans room)
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro caller regs fields count bank payload tmp buf r cut Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts wide workers
  obtain ⟨dst,host,labels,rates⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts ((le_max_left ..).trans caps)
    ((le_max_left ..).trans sc) ((le_max_right ..).trans sc) wide workers
  refine ⟨dst,host,labels,?_⟩
  intro D R localRoom leafRoom
  obtain ⟨closure,idle,active⟩ := rates D R localRoom leafRoom
  obtain ⟨H,fan,parent,src,F,machine,program,cost,⟨C,bound⟩,fs,ps,fp,run⟩ :=
    preparedWideNode blocks registers directory counters split source temp buffer D R dst host active idle
      ((le_max_left ..).trans rest) unique sourceOff bankOff payloadBank
  obtain ⟨code,pack⟩ := packedWideNodeFromControls machine program fan parent src fp fs ps r fields cut count tmp buf
  have nd : (parentMoveReset r fields cut count tmp buf).Nodup := by
    have mapped : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
        (registers 38) counters temp buffer).map caller = parentMoveReset r fields cut count tmp buf := by
      simp only [parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
      rfl
    exact mapped ▸ unique.map caller.injective
  choose ctrl ready _ _ using fun p : CutoffNodeInput =>
    parentControlSeed p r fields cut count tmp buf nd (List.replicate p.w blank) (by simp)
  choose seed packed using fun p => pack p (ctrl p) (ready p)
  let place := SweepFile.Exit.chart 0 H
  refine ⟨closure,_,F,fun f => embProg place id (machine f),code,fan.trans place,returnedFan fan,
    fun p => flatStageSeed (seed p),cost,C,bound,?_⟩
  intro p pos rows align off wide children fuel
  let time := fun i : ℕ => if h : i < nodeChildren5.length then
    cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node ⟨i,h⟩) else 0
  have exec := run p pos rows align off wide (fun _ _ _ _ _ => children _) (fun _ _ _ => children _)
  have result := packed p _ exec
  have bill : (nodeProgram.map (wideChildBill time)).sum =
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i) := by
    rw [wideChildBill_sum]
    exact Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)
  rw [← bill]
  exact result

end IntegerMultBounds.MathlibTM2.M6.BitNode
