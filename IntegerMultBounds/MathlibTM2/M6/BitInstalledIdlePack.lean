module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledChildPayload
public import IntegerMultBounds.MathlibTM2.M6.BitCopyPayloadBank
public import IntegerMultBounds.MathlibTM2.M6.BitFlatIdleWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedIdlePackNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- The installed machine and exact read for one idle directory entry. -/
def IdlePackOn {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (minLocal minLeaf : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (stage : Fin 9) (k : Fin 222) (index : Fin nodeChildren5.length) : Prop :=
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
    let H := (T+N)+10
    let worker := fun j => embProg place id (host j)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let table := fun j => embProg share id (worker j)
    let e := idleInterval stage k
    ∃ (code : Pr Label (B+H) Q prime U) (setup swaps rate : ℕ),
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      64*p.cutoff < 49*(p.w+1) →
      (4096*p.cutoff < 49*(nodeChildren5[index.val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p index) →
      let valid := fun S : Stacks H prime =>
        MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
      let W := p.idleWidth*142080
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := 128)
        (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
      let clean := fun S : Stacks (B+H) prime => ∀ k : Fin B, 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
      let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2
      ∀ record dest q (x : Fin (M^128*W) → ZMod 2) u S,
        ready record dest q x S → clean S → valid (embStk share S) →
        ∃ z F n y, Exec table code (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n (price+3*cleanupWeight (S.L (ports owner)) (S.R (ports owner))+
            rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
          ready record dest q y F ∧ clean F ∧ valid (embStk share F) ∧
          parentIntervalRead stage k (p.w+1) W x y

private theorem wideChildActive (p : CutoffNodeInput) (index : Fin nodeChildren5.length)
    (wide : 64*p.cutoff < 49*(p.w+1)) : p.cutoff < (scheduledChild prime p.node index).width := by
  change p.cutoff < nodeChildren5[index.val]*(p.node.width/64)
  rw [p.width,Nat.mul_div_cancel_left _ (by decide)]
  exact (show p.cutoff < p.w+1 by omega).trans_le (Nat.le_mul_of_pos_left _ (nodeChildren5_bounds index).1)

/-- Permute the selected idle interval into packed order, execute its scheduled
child on the stage dispatcher, and restore the physical order of the owner word. -/
theorem installedIdlePack {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer)
    {N Q : ℕ} {P : Type} (minLocal minLeaf : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (program : Fin nodeChildren5.length → Pr (Option (P ⊕ K)) ((T+N)+10) Q prime U)
    (run : ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R → RestoredChildPrograms blocks registers directory counters split source temp buffer D R dst host program)
    (capacity : rowSwapBlock.states ≤ Q) (stage : Fin 9) (k : Fin 222) (index : Fin nodeChildren5.length) :
    (let e := idleInterval stage k; nodeChildren5[index.val] = e.2-e.1) →
    (∀ j, source.castAdd N ≠ (split j).castAdd N) →
    IdlePackOn blocks registers directory counters split source temp buffer minLocal minLeaf dst host stage k index := by
  intro rank payloadBank
  unfold IdlePackOn
  intro caller regs fields count bank payload tmp buf r cut place Label H worker ports owner share table e
  have ordered := Nat.succ_le_succ (idleBounds stage k).1
  have fits := Nat.succ_le_succ (idleBounds stage k).2
  obtain ⟨code,setup,swaps,rate,compile⟩ := intervalPayloadBank worker (program index) (place payload)
    capacity (e.1+1) (e.2+1) 64 (by decide) ordered fits
  refine ⟨code,setup,swaps,rate,?_⟩
  intro D R localRoom leafRoom p pos rows label off wide recurse valid W M inst ready clean price record dest q x u S stored free privateReady
  obtain ⟨op,atIndex⟩ := BandMoveAt.atIndex (eligible := fun _ => True) p blocks pos rows label index (wideChildActive p index wide) trivial
  obtain ⟨transfer,childRun⟩ := RestoredChildPrograms.payload blocks registers directory counters split source temp buffer
    sourceOff D R dst host program (run D R localRoom leafRoom) index p op atIndex pos rows label payloadBank off recurse
  let lane := phaseIntervalChild (e.1+1) (e.2+1) (p.w+1) W 64
  have width : op.record.width = lane.width := by
    change op.child.node.width = ((e.2+1)-(e.1+1))*(p.w+1)
    rw [op.node,atIndex]
    change nodeChildren5[index.val]*(p.node.width/64) = _
    rw [p.width,Nat.mul_div_cancel_left _ (by decide),Nat.add_sub_add_right]
    exact congrArg (·*(p.w+1)) rank
  have execute := compile p op W (Nat.mul_pos p.idlePositive (by decide)) rfl width record dest q price valid
    (fun same => transfer (fun k h => ⟨(same k h).1.symm,(same k h).2.symm⟩))
  have runInterval := execute childRun
  let size := intervalChild_volume ordered fits (p.w+1) W
  let input := fun k => x (Fin.cast size k)
  obtain ⟨z,F,n,exec,user,bill,out,empty,ctrl⟩ := runInterval input u S
    (by simpa only [input,Fin.cast_cast,Fin.cast_refl,id_eq] using stored) free privateReady
  refine ⟨z,F,n,_,exec,user,bill,out,empty,ctrl,?_⟩
  intro k
  simp only [Fin.cast_cast,Fin.cast_refl,id_eq]
  rfl

end IntegerMultBounds.MathlibTM2.M6.BitNode
