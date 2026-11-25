module

public import IntegerMultBounds.MathlibTM2.M6.BitWideCapacity

public import IntegerMultBounds.MathlibTM2.M6.BitWideProgramJoin
public import IntegerMultBounds.MathlibTM2.M6.BitWideStageWindow
public import IntegerMultBounds.MathlibTM2.M6.BitWideIdleCost

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance stageWindowNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Execute a stage and the following remainder using the chart left by the stage. -/
theorem preparedStageWindow {U K : Type} {T : ℕ} (blocks : ℕ) (stage window : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (active : WideStageOn blocks stage registers directory counters split temp buffer D R dst host)
    (installed : ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host window idleCopies[j.val].2 (idleDirectoryIndex (window,j))) :
    wideNodeStates ≤ Q →
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let reset := parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer
    reset.Nodup → idleSource ∉ reset → (∀ j k, bank j ≠ regs k) → (∀ j, caller idleSource ≠ bank j) →
    ∃ (H : ℕ) (live : Fin (142081+2) ↪ Fin H) (control : Fin (T+N) ↪ Fin H)
      (source : Fin 9 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧
      (∀ i j, live i ≠ control j) ∧
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun stage phase j => stagePhaseChild stage phase (invocationPart j)
      64*p.cutoff < 49*(p.w+1) →
      (∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child stage phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child stage phase j i)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let idx (j : Fin idleCopies.length) := idleDirectoryIndex (window,j)
      (∀ j, 4096*p.cutoff < 49*(nodeChildren5[(idx j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) localRate leafRate p (idx j)) →
      WideProgramRun machine program live control source V
        (fun C S => MoveControls p r fields cut count (caller temp) (caller buffer) C ∧
          ∀ i, S.R i = sweepSeedWords p i.succ)
        (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
          flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)))
        [.stage stage,.remainder window.val]
        (cost p+wideChildBill time (.stage stage)+∑ j : Fin idleCopies.length, time (idx j).val) := by
  have build := preparedWideStage blocks stage registers directory counters split temp buffer D R dst host active
  intro cap caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨C,full,control,seed,flat,F,table,code,cost,bound,fs,cs,sf,fc,ff,cf,stages⟩ := build ((stageStates_le stage).trans cap)
  let G := B+((T+N)+10)
  let front := Fin.castAddEmb G (n := C)
  obtain ⟨idle,setup,swaps,rate,run⟩ := wideStageWindow blocks registers directory counters split idleSource temp buffer D R
    dst host window installed full control flat table code (fun i => fc _) (fun i => ff _) cf unique so bo sb
  let owners := (Fin.castAddEmb 2 (n := 142081)).trans full
  let slot := ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24).castAdd ((T+N)+10)
  let selected := fun j : Fin idleCopies.length => idleTape window idleCopies[j.val]
  let arena := fun j => Record.payloadBank (owners (selected j)) slot
  let place := Fin.castAddEmb 10 (n := T+N)
  let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24) (place (caller idleSource))
  let idleTable := fun j f => embProg (arena j) id (embProg share id (embProg place id (host f)))
  let idleBody := fun label : Fin idleCopies.length × Option (P ⊕ K) =>
      embProg id (Prod.mk label.1) (idleTable label.1 label.2)
  let machine := Sum.elim (fun f => embProg front Sum.inl (table f)) (fun f => embProg id Sum.inr (idleBody f))
  have apart (i : Fin C) (j : Fin G) : front i ≠ j.natAdd C := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = C+j.val at h
    omega
  let idleWork (p : CutoffNodeInput) := ∑ j, wideIdleLocal N B G (setup j) (swaps j) (rate j) p
  refine ⟨C+G,full.trans front,control.trans front,seed.trans front,_,machine,(embProg front Sum.inl code).seq (embProg id Sum.inr idle),
    (fun p => cost p+143*p.cells+idleWork p),?_,fun i j => front.injective.ne (fs i j),
    fun i j => front.injective.ne (cs i j),fun i j => front.injective.ne (fc i j),?_⟩
  · obtain ⟨A,bounded⟩ := bound
    obtain ⟨I,idleBound⟩ := wideIdleLocal_bound N B G setup swaps rate
    refine ⟨(A+(143 : ℕ))+I,fun p => ?_⟩
    have power : 1 ≤ ((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.w)) M8.Machine.BudgetBound.exponent_range.1.le
    rw [Nat.cast_add,add_mul (A+((143 : ℕ) : ℝ)) I]
    apply add_le_add _ (idleBound p)
    rw [Nat.cast_add,Nat.cast_mul,add_mul A]
    exact add_le_add (bounded p) (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) power) (Nat.cast_nonneg _))
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec x u S rep weight headers empty
  obtain ⟨ctrl,words⟩ := headers
  let price := fun stage =>
        ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum
  let idleChild := fun j => cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))
  let W := p.idleWidth*142080
  let M := prime^(p.w+1)
  let idlePrice (j : Fin idleCopies.length) := 300*p.cells+((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
        (cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))+
          2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+4*(2*p.cells+4)+
          rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells))+4*(B-1)+1)+4*(B+((T+N)+10))+1+14*p.cells+19
  obtain ⟨v,E,m,a,start,same,paid,owners,stock,keepC,keepS,_,chart,chartScratch,act⟩ :=
    stages localRate leafRate localRoom leafRoom p pos rows align off (by omega) rec x (embDn front u) (embStk front S) rep weight ctrl words
      (fun l f c s => empty _ (fun i => front.injective.ne (f i)) (fun i => front.injective.ne (c i)) (fun i => front.injective.ne (s i)))
  let saved : Set (Fin C) := Set.range control ∪ Set.range seed
  have kept l (h : l ∈ saved) : E.L l = S.L (front l) ∧ E.R l = S.R (front l) := by
    rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact keepC j
    · exact keepS j
  obtain ⟨y,L,z,t,exec,bill,user,quiet,out,compact,_,_,action⟩ := run localRate leafRate localRoom leafRoom p pos rows align off wide idleRec x u S
    (cost p+8*(S.R (front (control cut))).length+price stage)
    (Piece.stage stage).run saved
    ⟨v,E,m,a,start,same,paid,owners,stock,kept,fun j _ => keepC j,chart,chartScratch,act⟩
    (fun j => empty _ (fun _ => apart _ _) (fun _ => apart _ _) (fun _ => apart _ _)) ctrl
  refine ⟨z,L,t,y,exec,user,?_,out,compact,?_,?_,?_⟩
  · intro js nd
    apply (bill js nd).trans
    apply Nat.add_le_add_left
    have split : (∑ j,idlePrice j) = (∑ j,idleChild j)+idleWork p := by
      unfold idleWork
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [idlePrice,idleChild,wideIdleLocal,W,M,G]
      ac_rfl
    have digits : (S.R (front (control cut))).length = p.root.width.size := by
      have h := ctrl.stop
      change S.R (front (control cut)) = _ at h
      rw [h,length_binSyms]
    have atIdle j : time (idx j).val = idleChild j := dif_pos (idx j).isLt
    change cost p+8*(S.R (front (control cut))).length+price stage+((∑ j,idlePrice j)+1) ≤
      cost p+143*V+idleWork p+price stage+∑ j,time (idx j).val
    simp only [atIdle]
    rw [split,digits]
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
