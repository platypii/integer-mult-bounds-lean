module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedStageHandoff
public import IntegerMultBounds.MathlibTM2.M6.BitFramedPreparedStage
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedStageWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedStageWindowNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- A row-machine segment and its scheduled child bill. -/
def FramedWideProgram {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (entryCode : Pr P T Q prime U) (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T)
    (pieces : List Piece) : Prop :=
    ∃ (H : ℕ) (live : Fin (142081+2) ↪ Fin H) (control : Fin rowT ↪ Fin H)
      (source : Fin 9 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧
      (∀ i j, live i ≠ control j) ∧
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entryCode base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      WideProgramRun machine program live control source V
        (fun C S => MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer C ∧
          ∀ i, S.R i = sweepSeedWords p i.succ)
        (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
          flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)))
        pieces (cost p+(pieces.map (wideChildBill time)).sum)

def FramedChartedProgram {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (entryCode : Pr P T Q prime U) (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T)
    (pieces : List Piece) : Prop :=
    ∃ (H : ℕ) (live : Fin (142081+2) ↪ Fin H) (control : Fin rowT ↪ Fin H)
      (source : Fin 9 ↪ Fin H) (chart : Fin 6 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧
      (∀ i j, live i ≠ control j) ∧ (∀ i j, live i ≠ chart j) ∧ (∀ i j, control i ≠ chart j) ∧
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entryCode base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan live x S →
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk control S) →
        (∀ i, S.R (source i) = sweepSeedWords p i.succ) →
        (∀ l, (∀ i, live i ≠ l) → (∀ i, control i ≠ l) → (∀ i, source i ≠ l) → S.L l = [] ∧ S.R l = []) →
        ∃ z G t y, Exec machine program (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (cost p+(pieces.map (wideChildBill time)).sum) ∧ HelperFan live y G ∧
          (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (G.L j) (G.R j) ≤ 2*V+4) ∧
          (∀ j, G.L (control j) = S.L (control j) ∧ G.R (control j) = S.R (control j)) ∧
          (∀ j, G.L (source j) = S.L (source j) ∧ G.R (source j) = S.R (source j)) ∧
          (∀ i : Fin 4, G.R (chart (i.castAdd 2)) = stageChartWords (p.w+1) (p.idleWidth*142080) false i) ∧
          (∀ i : Fin 2, G.R (chart (i.natAdd 4)) = []) ∧
          ∀ j : Fin (p.idleWidth*142080),
            let addr := fun v =>
              flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)
            readRoles addr y = runPieces pieces (readRoles addr x)

theorem FramedChartedProgram.appendWindow {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) (swapRoom : rowSwapBlock.states ≤ Q)
    (pieces : List Piece) (window : Fin 9) (before : FramedChartedProgram host entryCode base out pieces) :
    FramedChartedProgram host entryCode base out (pieces++[.remainder window.val]) := by
  obtain ⟨C,full,control,seed,flat,F,table,code,cost,bound,fs,cs,fc,ff,cf,stages⟩ := before
  let B := rowSwapBlock.tapes+35
  let G := B+T
  let front := Fin.castAddEmb G (n := C)
  obtain ⟨idle,idleWork,idleBound,run⟩ := framedStageHandoff host base out apart ports baseOff outOff entryCode framed chain capacity swapRoom window full control flat table code (fun i => fc _) (fun i => ff _) cf
  let owners := (Fin.castAddEmb 2 (n := 142081)).trans full
  let slot := ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24).castAdd T
  let selected := fun j : Fin idleCopies.length => idleTape window idleCopies[j.val]
  let arena := fun j => Record.payloadBank (owners (selected j)) slot
  let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24) (base rowSource)
  let idleTable := fun j f => embProg (arena j) id (embProg share id (host f))
  let idleBody := fun label : Fin idleCopies.length × P =>
      embProg id (Prod.mk label.1) (idleTable label.1 label.2)
  let machine := Sum.elim (fun f => embProg front Sum.inl (table f)) (fun f => embProg id Sum.inr (idleBody f))
  have apart (i : Fin C) (j : Fin G) : front i ≠ j.natAdd C := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = C+j.val at h
    omega
  refine ⟨C+G,full.trans front,control.trans front,seed.trans front,flat.trans front,_,machine,(embProg front Sum.inl code).seq (embProg id Sum.inr idle),
    (fun p => cost p+idleWork p),?_,fun i j => front.injective.ne (fs i j),
    fun i j => front.injective.ne (cs i j),fun i j => front.injective.ne (fc i j),fun i j => front.injective.ne (ff i j),fun i j => front.injective.ne (cf i j),?_⟩
  · obtain ⟨A,bounded⟩ := bound
    obtain ⟨I,idleBound⟩ := idleBound
    exact ⟨A+I,fun p => by simpa only [Nat.cast_add,add_mul] using add_le_add (bounded p) (idleBound p)⟩
  intro p blocks pos rows align wide localRate leafRate smaller V time x u S rep weight ctrl words empty
  let idx (j : Fin idleCopies.length) := idleDirectoryIndex (window,j)
  let price := (pieces.map (wideChildBill time)).sum
  let idleChild := fun j => cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))
  let W := p.idleWidth*142080
  let M := prime^(p.w+1)
  obtain ⟨v,E,m,a,start,same,paid,owners,stock,keepC,keepS,chart,chartScratch,act⟩ :=
    stages p blocks pos rows align wide localRate leafRate smaller x (embDn front u) (embStk front S) rep weight ctrl words
      (fun l f c s => empty _ (fun i => front.injective.ne (f i)) (fun i => front.injective.ne (c i)) (fun i => front.injective.ne (s i)))
  let saved : Set (Fin C) := Set.range control ∪ Set.range seed
  have kept l (h : l ∈ saved) : E.L l = S.L (front l) ∧ E.R l = S.R (front l) := by
    rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact keepC j
    · exact keepS j
  obtain ⟨y,L,z,t,exec,bill,user,quiet,out,compact,chartOut,tempsOut,action⟩ := run p blocks pos rows align wide localRate leafRate smaller x u S
    (cost p+price)
    (runPieces pieces) saved
    ⟨v,E,m,a,start,same,paid,owners,stock,kept,fun j _ => keepC j,chart,chartScratch,act⟩
    (fun j => empty _ (fun _ => apart _ _) (fun _ => apart _ _) (fun _ => apart _ _)) ctrl
  refine ⟨z,L,t,y,exec,user,?_,out,compact,?_,?_,chartOut,tempsOut,?_⟩
  · intro js nd
    apply (bill js nd).trans
    apply Nat.add_le_add_left
    have atIdle j : time (idx j).val = idleChild j := dif_pos (idx j).isLt
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    change cost p+price+(idleWork p+∑ j : Fin idleCopies.length,idleChild j) ≤
      cost p+idleWork p+(price+(if h : window.val < 9 then _ else 0))
    rw [dif_pos window.isLt]
    change _ ≤ cost p+idleWork p+(price+∑ j : Fin idleCopies.length,time (idx j).val)
    simp only [atIdle]
    omega
  · intro j
    exact quiet _ (fun i => front.injective.ne (fc _ _)) (fun k eq => Or.inl ⟨j,(front.injective eq).symm⟩)
  · intro j
    exact quiet _ (fun i => front.injective.ne (fs _ _)) (fun k eq => Or.inr ⟨j,(front.injective eq).symm⟩)
  · intro j
    simpa only [runPieces,List.foldl_append,List.foldl_cons,List.foldl_nil] using action j

/-- Execute a framed stage and retain the chart for subsequent idle sweeps. -/
theorem framedChartedStage :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9),
    preparedWideStates stage ≤ Q →
    FramedChartedProgram host entryCode base out [.stage stage] := by
  obtain ⟨need,build⟩ := framedPreparedStage
  refine ⟨need,?_⟩
  intro P U T Q enough host base out disjoint ports baseOff outOff entryCode framed chain stage cap
  obtain ⟨H,fan,parent,src,chart,F,body,code,L,lb,fs,ps,_,fp,fc,pc,run⟩ :=
    build enough host base out disjoint ports baseOff outOff entryCode framed chain stage cap
  refine ⟨H,fan,parent,src,chart,F,body,code,fun p => L p+8*p.root.width.size,?_,fs,ps,fp,fc,pc,?_⟩
  · obtain ⟨C,h⟩ := lb
    refine ⟨C+142,fun p => ?_⟩
    have dim := p.remainderSetup_le 1
    have bound : 8*p.root.width.size ≤ 142*p.cells := by omega
    have volume : (p.cells : ℝ) ≤ p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
    have digit := (Nat.cast_le (α := ℝ)).mpr bound
    rw [Nat.cast_mul,Nat.cast_mul] at digit
    rw [Nat.cast_add,Nat.cast_mul,add_mul]
    exact add_le_add (h p) (digit.trans (mul_le_mul_of_nonneg_left volume (by positivity)))
  intro p blocks pos rows align wide D R smaller V time x u S live stock ctrl words free
  obtain ⟨z,F,t,y,exec,user,paid,done,weight,cp,sp,_,chartOut,tempsOut,act⟩ :=
    run p blocks pos rows align wide D R smaller x u S live stock ctrl words free
  have digits := ctrl.stop
  change S.R (parent (rowRegisters 38)) = _ at digits
  rw [digits,length_binSyms] at paid
  refine ⟨z,F,t,y,exec,user,?_,done,weight,cp,sp,chartOut,tempsOut,act⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  exact paid

theorem FramedChartedProgram.toProgram {P U : Type} {T Q : ℕ} {host : P → Pr P T Q prime U}
    {entry : Pr P T Q prime U} {base : Fin rowT ↪ Fin T} {out : Fin (142081+2) ↪ Fin T} {pieces : List Piece}
    (h : FramedChartedProgram host entry base out pieces) : FramedWideProgram host entry base out pieces := by
  obtain ⟨H,fan,parent,src,_,F,body,code,L,lb,fs,ps,fp,_,_,run⟩ := h
  refine ⟨H,fan,parent,src,F,body,code,L,lb,fs,ps,fp,?_⟩
  intro p blocks pos rows align wide D R smaller V time x u S live stock headers free
  obtain ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,_,_,act⟩ :=
    run p blocks pos rows align wide D R smaller x u S live stock headers.1 headers.2 free
  exact ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,fun _ ⟨j,eq⟩ => eq ▸ act j⟩

/-- Execute a framed stage and its following remainder from the live row controls. -/
theorem framedStageWindow :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage window : Fin 9),
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) → rowSwapBlock.states ≤ Q →
    preparedWideStates stage ≤ Q →
    FramedWideProgram host entryCode base out [.stage stage,.remainder window.val] := by
  obtain ⟨need,build⟩ := framedChartedStage
  refine ⟨need,?_⟩
  intro P U T Q enough host base out disjoint ports baseOff outOff entryCode framed chain stage window capacity swapRoom cap
  have first := build enough host base out disjoint ports baseOff outOff entryCode framed chain stage cap
  exact (first.appendWindow host base out disjoint ports baseOff outOff entryCode framed chain capacity swapRoom _ window).toProgram

end IntegerMultBounds.MathlibTM2.M6.BitNode
