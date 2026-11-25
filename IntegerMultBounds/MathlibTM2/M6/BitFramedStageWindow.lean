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
  obtain ⟨need,build⟩ := framedPreparedStage
  refine ⟨need,?_⟩
  intro P U T Q enough host base out disjoint ports baseOff outOff entryCode framed chain stage window capacity swapRoom cap
  obtain ⟨C,full,control,seed,flat,F,table,code,cost,bound,fs,cs,sf,fc,ff,cf,stages⟩ :=
    build enough host base out disjoint ports baseOff outOff entryCode framed chain stage cap
  let B := rowSwapBlock.tapes+35
  let G := B+T
  let front := Fin.castAddEmb G (n := C)
  obtain ⟨idle,idleWork,idleBound,run⟩ := framedStageHandoff host base out disjoint ports baseOff outOff entryCode framed chain capacity swapRoom window full control flat table code (fun i => fc _) (fun i => ff _) cf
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
  refine ⟨C+G,full.trans front,control.trans front,seed.trans front,_,machine,(embProg front Sum.inl code).seq (embProg id Sum.inr idle),
    (fun p => cost p+143*p.cells+idleWork p),?_,fun i j => front.injective.ne (fs i j),
    fun i j => front.injective.ne (cs i j),fun i j => front.injective.ne (fc i j),?_⟩
  · obtain ⟨A,bounded⟩ := bound
    obtain ⟨I,idleBound⟩ := idleBound
    refine ⟨(A+(143 : ℕ))+I,fun p => ?_⟩
    have power : 1 ≤ ((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.w)) M8.Machine.BudgetBound.exponent_range.1.le
    rw [Nat.cast_add,add_mul (A+((143 : ℕ) : ℝ)) I]
    apply add_le_add _ (idleBound p)
    rw [Nat.cast_add,Nat.cast_mul,add_mul A]
    exact add_le_add (bounded p) (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) power) (Nat.cast_nonneg _))
  intro p blocks pos rows align wide localRate leafRate smaller V time x u S rep weight headers empty
  let idx (j : Fin idleCopies.length) := idleDirectoryIndex (window,j)
  obtain ⟨ctrl,words⟩ := headers
  let price := fun stage =>
        ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum
  let idleChild := fun j => cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))
  let W := p.idleWidth*142080
  let M := prime^(p.w+1)
  obtain ⟨v,E,m,a,start,same,paid,owners,stock,keepC,keepS,_,chart,chartScratch,act⟩ :=
    stages p blocks pos rows align wide localRate leafRate smaller x (embDn front u) (embStk front S) rep weight ctrl words
      (fun l f c s => empty _ (fun i => front.injective.ne (f i)) (fun i => front.injective.ne (c i)) (fun i => front.injective.ne (s i)))
  let saved : Set (Fin C) := Set.range control ∪ Set.range seed
  have kept l (h : l ∈ saved) : E.L l = S.L (front l) ∧ E.R l = S.R (front l) := by
    rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact keepC j
    · exact keepS j
  obtain ⟨y,L,z,t,exec,bill,user,quiet,out,compact,_,_,action⟩ := run p blocks pos rows align wide localRate leafRate smaller x u S
    (cost p+8*(S.R (front (control (rowRegisters 38)))).length+price stage)
    (Piece.stage stage).run saved
    ⟨v,E,m,a,start,same,paid,owners,stock,kept,fun j _ => keepC j,chart,chartScratch,act⟩
    (fun j => empty _ (fun _ => apart _ _) (fun _ => apart _ _) (fun _ => apart _ _)) ctrl
  refine ⟨z,L,t,y,exec,user,?_,out,compact,?_,?_,?_⟩
  · intro js nd
    apply (bill js nd).trans
    apply Nat.add_le_add_left
    have digits : (S.R (front (control (rowRegisters 38)))).length = p.root.width.size := by
      have h := ctrl.stop
      change S.R (front (control (rowRegisters 38))) = _ at h
      rw [h,length_binSyms]
    have atIdle j : time (idx j).val = idleChild j := dif_pos (idx j).isLt
    have windowBill : ([Piece.stage stage,.remainder window.val].map (wideChildBill time)).sum =
        price stage+∑ j : Fin idleCopies.length, time (idx j).val := by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      change price stage+(if h : window.val < 9 then _ else 0) = _
      rw [dif_pos window.isLt]
    rw [windowBill]
    change cost p+8*(S.R (front (control (rowRegisters 38)))).length+price stage+(idleWork p+∑ j : Fin idleCopies.length,idleChild j) ≤
      cost p+143*V+idleWork p+(price stage+∑ j,time (idx j).val)
    simp only [atIdle]
    rw [digits]
    have h := p.remainderSetup_le 1
    change _ ≤ (49+93*1)*V at h
    omega
  · intro j
    exact quiet _ (fun i => front.injective.ne (fc _ _)) (fun k eq => Or.inl ⟨j,(front.injective eq).symm⟩)
  · intro j
    exact quiet _ (fun i => front.injective.ne (fs _ _)) (fun k eq => Or.inr ⟨j,(front.injective eq).symm⟩)
  · rintro _ ⟨j,rfl⟩
    exact action j

end IntegerMultBounds.MathlibTM2.M6.BitNode
