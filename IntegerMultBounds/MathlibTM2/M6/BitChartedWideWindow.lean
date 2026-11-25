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

noncomputable local instance chartedWindowNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

def ChartedWideProgram {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (pieces : List Piece) : Prop :=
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
      (source : Fin 9 ↪ Fin H) (chart : Fin 6 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧
      (∀ i j, live i ≠ control j) ∧ (∀ i j, live i ≠ chart j) ∧ (∀ i j, control i ≠ chart j) ∧
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun stage phase j => stagePhaseChild stage phase (invocationPart j)
      64*p.cutoff < 49*(p.w+1) →
      (∀ stage phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child stage phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child stage phase j i)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let idx (window : Fin 9) (j : Fin idleCopies.length) := idleDirectoryIndex (window,j)
      (∀ window j, 4096*p.cutoff < 49*(nodeChildren5[(idx window j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) localRate leafRate p (idx window j)) →
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan live x S →
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        MoveControls p r fields cut count (caller temp) (caller buffer) (embStk control S) →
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

theorem ChartedWideProgram.appendWindow {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (pieces : List Piece) (window : Fin 9) (before : ChartedWideProgram blocks registers directory counters split idleSource temp buffer D R dst host pieces)
    (installed : ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host window idleCopies[j.val].2 (idleDirectoryIndex (window,j))) :
    ChartedWideProgram blocks registers directory counters split idleSource temp buffer D R dst host (pieces++[.remainder window.val]) := by
  have build := before
  intro cap caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨C,full,control,seed,flat,F,table,code,cost,bound,fs,cs,fc,ff,cf,stages⟩ := build cap unique so bo sb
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
  refine ⟨C+G,full.trans front,control.trans front,seed.trans front,flat.trans front,_,machine,(embProg front Sum.inl code).seq (embProg id Sum.inr idle),
    (fun p => cost p+143*p.cells+idleWork p),?_,fun i j => front.injective.ne (fs i j),
    fun i j => front.injective.ne (cs i j),fun i j => front.injective.ne (fc i j),fun i j => front.injective.ne (ff i j),fun i j => front.injective.ne (cf i j),?_⟩
  · obtain ⟨A,bounded⟩ := bound
    obtain ⟨I,idleBound⟩ := wideIdleLocal_bound N B G setup swaps rate
    refine ⟨(A+(143 : ℕ))+I,fun p => ?_⟩
    have power : 1 ≤ ((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.w)) M8.Machine.BudgetBound.exponent_range.1.le
    rw [Nat.cast_add,add_mul (A+((143 : ℕ) : ℝ)) I]
    apply add_le_add _ (idleBound p)
    rw [Nat.cast_add,Nat.cast_mul,add_mul A]
    exact add_le_add (bounded p) (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) power) (Nat.cast_nonneg _))
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec x u S rep weight ctrl words empty
  let price := (pieces.map (wideChildBill time)).sum
  let idleChild := fun j => cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx window j))
  let W := p.idleWidth*142080
  let M := prime^(p.w+1)
  let idlePrice (j : Fin idleCopies.length) := 300*p.cells+((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
        (cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx window j))+
          2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+4*(2*p.cells+4)+
          rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells))+4*(B-1)+1)+4*(B+((T+N)+10))+1+14*p.cells+19
  obtain ⟨v,E,m,a,start,same,paid,owners,stock,keepC,keepS,chart,chartScratch,act⟩ :=
    stages localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec x (embDn front u) (embStk front S) rep weight ctrl words
      (fun l f c s => empty _ (fun i => front.injective.ne (f i)) (fun i => front.injective.ne (c i)) (fun i => front.injective.ne (s i)))
  let saved : Set (Fin C) := Set.range control ∪ Set.range seed
  have kept l (h : l ∈ saved) : E.L l = S.L (front l) ∧ E.R l = S.R (front l) := by
    rcases h with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact keepC j
    · exact keepS j
  obtain ⟨y,L,z,t,exec,bill,user,quiet,out,compact,chartOut,tempsOut,action⟩ := run localRate leafRate localRoom leafRoom p pos rows align off wide (idleRec window) x u S
    (cost p+price)
    (runPieces pieces) saved
    ⟨v,E,m,a,start,same,paid,owners,stock,kept,fun j _ => keepC j,chart,chartScratch,act⟩
    (fun j => empty _ (fun _ => apart _ _) (fun _ => apart _ _) (fun _ => apart _ _)) ctrl
  refine ⟨z,L,t,y,exec,user,?_,out,compact,?_,?_,chartOut,tempsOut,?_⟩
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
    have atIdle j : time (idx window j).val = idleChild j := dif_pos (idx window j).isLt
    have total : ((pieces++[Piece.remainder window.val]).map (wideChildBill time)).sum =
        price+∑ j : Fin idleCopies.length, time (idx window j).val := by
      simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      change price+(if h : window.val < 9 then _ else 0) = _
      rw [dif_pos window.isLt]
    rw [total]
    change cost p+price+((∑ j,idlePrice j)+1) ≤ cost p+143*V+idleWork p+(price+∑ j,time (idx window j).val)
    simp only [atIdle]
    rw [split]
    have h := p.remainderSetup_le 1
    change _ ≤ (49+93*1)*V at h
    omega
  · intro j
    exact quiet _ (fun i => front.injective.ne (fc _ _)) (fun k eq => Or.inl ⟨j,(front.injective eq).symm⟩)
  · intro j
    exact quiet _ (fun i => front.injective.ne (fs _ _)) (fun k eq => Or.inr ⟨j,(front.injective eq).symm⟩)
  · intro j
    simpa only [runPieces,List.foldl_append,List.foldl_cons,List.foldl_nil] using action j

/-- Stage eight prepares one chart for all three final live remainder windows. -/
theorem lastWideWindows {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (active : WideStageOn blocks 8 registers directory counters split temp buffer D R dst host)
    (idle : ∀ w : Fin 9, ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host w idleCopies[j.val].2 (idleDirectoryIndex (w,j))) :
    ChartedWideProgram blocks registers directory counters split idleSource temp buffer D R dst host [.stage 8,.remainder 6,.remainder 7,.remainder 8] := by
  have stage : ChartedWideProgram blocks registers directory counters split idleSource temp buffer D R dst host [.stage 8] := by
    have build := preparedWideStage blocks 8 registers directory counters split temp buffer D R dst host active
    intro cap caller regs fields count bank r cut reset _ _ _ _
    obtain ⟨H,fan,parent,src,chart,F,body,code,L,lb,fs,ps,_,fp,fc,pc,run⟩ := build ((stageStates_le 8).trans cap)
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
    intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec x u S live stock ctrl words free
    obtain ⟨z,F,t,y,exec,user,paid,done,weight,cp,sp,_,chartOut,tempsOut,act⟩ :=
      run localRate leafRate localRoom leafRoom p pos rows align off (by omega) (rec 8) x u S live stock ctrl words free
    have digits := ctrl.stop
    change S.R (parent cut) = _ at digits
    rw [digits,length_binSyms] at paid
    refine ⟨z,F,t,y,exec,user,?_,done,weight,cp,sp,chartOut,tempsOut,act⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact paid
  let step := ChartedWideProgram.appendWindow blocks registers directory counters split idleSource temp buffer D R dst host
  have six := step _ 6 stage (idle 6)
  have seven := step _ 7 six (idle 7)
  have eight := step _ 8 seven (idle 8)
  exact eight

end IntegerMultBounds.MathlibTM2.M6.BitNode
