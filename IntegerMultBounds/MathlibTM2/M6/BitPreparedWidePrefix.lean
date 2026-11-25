module

public import IntegerMultBounds.MathlibTM2.M6.BitPreparedWidePair
public import IntegerMultBounds.MathlibTM2.M6.BitWideStageWindow
public import IntegerMultBounds.MathlibTM2.M6.BitWideBankPiece
public import IntegerMultBounds.MathlibTM2.M6.BitWideIdleCost

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance widePrefixNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- The first four entries of the selected node schedule on one owner bank. -/
theorem preparedWidePrefix {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (first : WideStageOn blocks 0 registers directory counters split temp buffer D R dst host)
    (second : WideStageOn blocks 1 registers directory counters split temp buffer D R dst host)
    (installed : ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host 0 idleCopies[j.val].2 (idleDirectoryIndex (0,j))) :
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
      (source : Fin 9 ↪ Fin H) (oldChart flat : Fin 6 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧ (∀ i j, source i ≠ flat j) ∧
      (∀ i j, live i ≠ control j) ∧ (∀ i j, live i ≠ flat j) ∧ (∀ i j, control i ≠ flat j) ∧
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun stage phase j => stagePhaseChild stage phase (invocationPart j)
      64*p.cutoff < 49*(p.w+1) →
      (∀ stage ∈ ([0,1] : List (Fin 9)), ∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child stage phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child stage phase j i)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let idx (j : Fin idleCopies.length) := idleDirectoryIndex (0,j)
      (∀ j, 4096*p.cutoff < 49*(nodeChildren5[(idx j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) localRate leafRate p (idx j)) →
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan live x S →
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        MoveControls p r fields cut count (caller temp) (caller buffer) (embStk control S) →
        (∀ i, S.R (source i) = sweepSeedWords p i.succ) →
        (∀ l, (∀ i, live i ≠ l) → (∀ i, control i ≠ l) → (∀ i, source i ≠ l) →
          S.L l = [] ∧ S.R l = []) →
        ∃ z G t y, Exec machine program (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (cost p+((nodeProgram.take 4).map (wideChildBill time)).sum) ∧ HelperFan live y G ∧
          (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (G.L j) (G.R j) ≤ 2*V+4) ∧
          (∀ j, G.L (control j) = S.L (control j) ∧ G.R (control j) = S.R (control j)) ∧
          (∀ j, G.L (source j) = S.L (source j) ∧ G.R (source j) = S.R (source j)) ∧
          (∀ l, (∀ i, live i ≠ l) → (∀ i, control i ≠ l) → (∀ i, source i ≠ l) → (∀ i, oldChart i ≠ l) → (∀ i, flat i ≠ l) →
            G.L l = S.L l ∧ G.R l = S.R l) ∧
          ∀ j : Fin (p.idleWidth*142080),
            let addr := fun v =>
              flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)
            readRoles addr y = runPieces (nodeProgram.take 4) (readRoles addr x) := by
  have pair := preparedWidePair blocks 0 1 registers directory counters split temp buffer D R dst host first second
  have worker := wideBankPiece (.bridge 0 1) (by simp [nodeProgram]) (Or.inl ⟨0,1,rfl⟩)
  have needed : worker.choose ≤ wideNodeStates := (le_max_left ..).trans (bankStates_le (.bridge 0 1) (by simp [nodeProgram]) (Or.inl ⟨0,1,rfl⟩))
  intro cap caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨C,full,control,seed,old,flat,F,table,code,cost,bound,fs,cs,sf,fc,ff,cf,stages⟩ := pair cap
  let G := B+((T+N)+10)
  let front := Fin.castAddEmb G (n := C)
  obtain ⟨idle,setup,swaps,rate,run⟩ := wideStageWindow blocks registers directory counters split idleSource temp buffer D R
    dst host 0 installed full control flat table code (fun i => fc _) (fun i => ff _) cf unique so bo sb
  let owners := (Fin.castAddEmb 2 (n := 142081)).trans full
  let slot := ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24).castAdd ((T+N)+10)
  let selected := fun j : Fin idleCopies.length => idleTape 0 idleCopies[j.val]
  let arena := fun j => Record.payloadBank (owners (selected j)) slot
  let place := Fin.castAddEmb 10 (n := T+N)
  let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24) (place (caller idleSource))
  let idleTable := fun j f => embProg (arena j) id (embProg share id (embProg place id (host f)))
  let idleBody := fun label : Fin idleCopies.length × Option (P ⊕ K) =>
      embProg id (Prod.mk label.1) (idleTable label.1 label.2)
  let machine := Sum.elim (fun f => embProg front Sum.inl (table f)) (fun f => embProg id Sum.inr (idleBody f))
  have size : 2 ≤ G := by dsimp only [G]; omega
  let temps := (Fin.castLEEmb size).trans (Fin.natAddEmb C)
  have apart (i : Fin C) (j : Fin G) : front i ≠ j.natAdd C := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = C+j.val at h
    omega
  obtain ⟨bridge,linear,bridgeRun⟩ := worker.choose_spec machine (full.trans front) (temps 0) (temps 1)
    (fun i => apart _ _) (fun i => apart _ _) (temps.injective.ne (by decide)) (needed.trans cap)
  let idleWork (p : CutoffNodeInput) := ∑ j, wideIdleLocal N B G (setup j) (swaps j) (rate j) p
  refine ⟨C+G,full.trans front,control.trans front,seed.trans front,old.trans front,flat.trans front,_,machine,((embProg front Sum.inl code).seq (embProg id Sum.inr idle)).seq bridge,(fun p => cost p+(linear+285)*p.cells+idleWork p),
    ?_,fun i j => front.injective.ne (fs i j),fun i j => front.injective.ne (cs i j),fun i j => front.injective.ne (sf i j),
    fun i j => front.injective.ne (fc i j),fun i j => front.injective.ne (ff i j),fun i j => front.injective.ne (cf i j),?_⟩
  · obtain ⟨A,bounded⟩ := bound
    obtain ⟨I,idleBound⟩ := wideIdleLocal_bound N B G setup swaps rate
    refine ⟨(A+(linear+285 : ℕ))+I,fun p => ?_⟩
    have power : 1 ≤ ((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.w)) M8.Machine.BudgetBound.exponent_range.1.le
    rw [Nat.cast_add,add_mul (A+((linear+285 : ℕ) : ℝ)) I]
    apply add_le_add _ (idleBound p)
    rw [Nat.cast_add,Nat.cast_mul,add_mul A]
    exact add_le_add (bounded p) (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) power) (Nat.cast_nonneg _))
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec x u S rep weight ctrl words empty
  let price := fun stage =>
        ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum
  let idleChild := fun j => cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))
  let W := p.idleWidth*142080
  let M := prime^(p.w+1)
  let idlePrice (j : Fin idleCopies.length) := 300*p.cells+((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
        (cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))+
          2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+4*(2*p.cells+4)+
          rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells))+4*(B-1)+1)+4*(B+((T+N)+10))+1+14*p.cells+19
  obtain ⟨v,E,m,a,start,same,paid,owners,stock,keepC,keepS,frame,chart,chartScratch,act⟩ :=
    stages localRate leafRate localRoom leafRoom p pos rows align off (by omega) rec x (embDn front u) (embStk front S) rep weight ctrl words
      (fun l f c s => empty _ (fun i => front.injective.ne (f i)) (fun i => front.injective.ne (c i)) (fun i => front.injective.ne (s i)))
  let saved (l : Fin C) := (∀ i, full i ≠ l) ∧ (∀ i, old i ≠ l) ∧ (∀ i, flat i ≠ l) ∨ l ∈ Set.range control ∨ l ∈ Set.range seed
  have kept l (h : saved l) : E.L l = S.L (front l) ∧ E.R l = S.R (front l) := by
    by_cases hc : ∃ i, control i = l
    · obtain ⟨i,rfl⟩ := hc
      exact keepC i
    by_cases hs : ∃ i, seed i = l
    · obtain ⟨i,rfl⟩ := hs
      exact keepS i
    obtain ⟨f,o,b⟩ := h.resolve_right (fun k => k.elim hc hs)
    exact frame l f (fun i eq => hc ⟨i,eq⟩) (fun i eq => hs ⟨i,eq⟩) o b
  obtain ⟨y,L,z,t,exec,bill,user,quiet,out,compact,_,_,action⟩ := run localRate leafRate localRoom leafRoom p pos rows align off wide idleRec x u S
    (cost p+16*(S.R (front (control cut))).length+price 0+price 1)
    (fun state => (Piece.stage 1).run ((Piece.stage 0).run state)) saved
    ⟨v,E,m,a,start,same,paid,owners,stock,kept,fun j _ => keepC j,chart,chartScratch,act⟩
    (fun j => empty _ (fun _ => apart _ _) (fun _ => apart _ _) (fun _ => apart _ _)) ctrl
  have scratch (i : Fin 2) : L.L (temps i) = [] ∧ L.R (temps i) = [] := by
    have h := quiet (temps i) (fun j => apart _ _) (fun j eq => False.elim (apart j _ eq))
    have blank := empty (temps i) (fun _ => apart _ _) (fun _ => apart _ _) (fun _ => apart _ _)
    exact ⟨h.1.trans blank.1,h.2.trans blank.2⟩
  have positive : 0 < (prime^(p.w+1))^128*(p.idleWidth*142080) := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos p.idlePositive (by decide))
  obtain ⟨z',F',m',out',step,last,localBill,ready,stock',frame',act'⟩ := bridgeRun positive y z L out compact
    (scratch 0).1 (scratch 0).2 (scratch 1).2
  refine ⟨z',F',t+m',out',exec.seq step,last.trans user,?_,ready,stock',?_,?_,?_,?_⟩
  · intro js nd
    apply ((bill.seq localBill) js nd).trans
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
    rw [wideChildBill,pieceChildCost_firstFour]
    change _ ≤ _+(price 0+price 1+∑ j,time (idx j).val)
    simp only [atIdle]
    change cost p+16*(S.R (front (control cut))).length+price 0+price 1+((∑ j,idlePrice j)+1)+linear*V ≤
      cost p+(linear+285)*V+idleWork p+(price 0+price 1+(∑ j,idleChild j))
    rw [split,digits,Nat.add_mul]
    have h := p.remainderSetup_le 1
    change _ ≤ (49+93*1)*V at h
    omega
  · intro j
    have h := quiet _ (fun i => front.injective.ne (fc _ _)) (fun k eq => Or.inr (Or.inl ⟨j,(front.injective eq).symm⟩))
    have k := frame' (front (control j)) (fun i => front.injective.ne (fc i j))
    exact ⟨k.1.trans h.1,k.2.trans h.2⟩
  · intro j
    have h := quiet _ (fun i => front.injective.ne (fs _ _)) (fun k eq => Or.inr (Or.inr ⟨j,(front.injective eq).symm⟩))
    have k := frame' (front (seed j)) (fun i => front.injective.ne (fs i j))
    exact ⟨k.1.trans h.1,k.2.trans h.2⟩
  · intro l f c s o b
    have h := quiet l (fun i => f _) (by
      rintro k rfl
      exact Or.inl ⟨fun i eq => f i (congrArg front eq),fun i eq => o i (congrArg front eq),
        fun i eq => b i (congrArg front eq)⟩)
    exact ⟨(frame' l f).1.trans h.1,(frame' l f).2.trans h.2⟩
  · intro j addr
    simp only [nodeProgram,List.take_succ_cons,List.take_zero,runPieces,List.foldl_cons,List.foldl_nil]
    rw [act' addr]
    apply congrArg (Piece.bridge 0 1).run
    simpa only [addr,V,W,M,CutoffNodeInput.cells,Fin.val_zero] using action j

end IntegerMultBounds.MathlibTM2.M6.BitNode
