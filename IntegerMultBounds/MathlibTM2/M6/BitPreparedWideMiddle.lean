module

public import IntegerMultBounds.MathlibTM2.M6.BitWideProgramBridge
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedWideSeven
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance wideMiddleNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

def InstalledWideProgram {U K : Type} {T : ℕ} (blocks : ℕ)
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
      (∀ stage, ∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child stage phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child stage phase j i)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let idx (w : Fin 9) (j : Fin idleCopies.length) := idleDirectoryIndex (w,j)
      (∀ w, ∀ j, 4096*p.cutoff < 49*(nodeChildren5[(idx w j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) localRate leafRate p (idx w j)) →
      WideProgramRun machine program live control source V
        (fun C S => MoveControls p r fields cut count (caller temp) (caller buffer) C ∧
          ∀ i, S.R i = sweepSeedWords p i.succ)
        (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
          flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)))
        pieces (cost p+(pieces.map (wideChildBill time)).sum)

theorem appendStageWindowBridge {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (pieces : List Piece) (stage window : Fin 9) (d s : ℕ)
    (scheduled : Piece.bridge d s ∈ nodeProgram)
    (before : InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host pieces)
    (active : WideStageOn blocks stage registers directory counters split temp buffer D R dst host)
    (idle : ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host window idleCopies[j.val].2 (idleDirectoryIndex (window,j))) :
    InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host ((pieces ++ [.stage stage,.remainder window.val]) ++ [.bridge d s]) := by
  have build := before
  have win := preparedStageWindow blocks stage window registers directory counters split idleSource temp buffer D R dst host active idle
  have worker := wideProgramBridge (.bridge d s) scheduled (Or.inl ⟨d,s,rfl⟩)
  have needed : worker.choose ≤ wideNodeStates := (le_max_right ..).trans (bankStates_le (.bridge d s) scheduled (Or.inl ⟨d,s,rfl⟩))
  intro room caller regs fields count bank r cut reset unique so bo sb
  have cap := room
  obtain ⟨m,x,c,src,A,f,ac,L,lb,xs,cs,xc,left⟩ := build cap unique so bo sb
  obtain ⟨n,y,e,t,B,g,bc,M,mb,yt,et,ye,right⟩ := win cap unique so bo sb
  obtain ⟨place,join⟩ := wideProgramJoin x c src y e t xc xs cs ye yt et f g ac bc
  let front := Fin.castAddEmb n (n := m)
  let body := Sum.elim (fun k => embProg front Sum.inl (f k)) (fun k => embProg place Sum.inr (g k))
  let prog := (embProg front Sum.inl ac).seq (embProg place Sum.inr bc)
  let live := x.trans front
  let parent := c.trans front
  let source := src.trans front
  obtain ⟨code,rate,finish⟩ := worker.choose_spec body prog live parent source (fun i j => front.injective.ne (xc i j))
    (fun i j => front.injective.ne (xs i j)) (needed.trans room)
  let ext := Fin.castAddEmb 2 (n := m+n)
  let emb := front.trans ext
  refine ⟨_,live.trans ext,parent.trans ext,source.trans ext,_,fun k => embProg ext id (body k),code,
    fun p => L p+M p+rate*p.cells,?_,fun i j => emb.injective.ne (xs i j),fun i j => emb.injective.ne (cs i j),
    fun i j => emb.injective.ne (xc i j),?_⟩
  · obtain ⟨C,h⟩ := lb
    obtain ⟨E,k⟩ := mb
    refine ⟨C+E+rate,fun p => ?_⟩
    have volume : (p.cells : ℝ) ≤ p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,add_mul,add_mul]
    exact add_le_add (add_le_add (h p) (k p)) (mul_le_mul_of_nonneg_left volume (Nat.cast_nonneg _))
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec
  let old := (pieces.map (wideChildBill time)).sum
  let st := wideChildBill time (.stage stage)
  let rem := ∑ j : Fin idleCopies.length, time (idx window j).val
  have total : ((((pieces ++ [Piece.stage stage,Piece.remainder window.val]) ++ [Piece.bridge d s]).map (wideChildBill time)).sum) = old+(st+rem) := by
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    change old+(st+(if h : window.val < 9 then _ else 0))+0 = _
    rw [dif_pos window.isLt,Nat.add_zero]
  rw [total,show L p+M p+rate*p.cells+(old+(st+rem)) = ((L p+old)+(M p+st+rem))+rate*V by dsimp only [V]; omega]
  apply finish
  · have := p.remainderSetup_le 1
    change 0 < p.cells
    omega
  apply join
  · intro P P' S S' same words h
    exact ⟨h.1.restore (fun j _ => same j),fun i => (words i).2.trans (h.2 i)⟩
  · exact left localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec
  · exact right localRate leafRate localRoom leafRoom p pos rows align off wide (rec stage) (idleRec window)

/-- The four consecutive stage-window-bridge groups reach the end of stage six. -/
theorem preparedWideMiddle {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (active : ∀ stage, WideStageOn blocks stage registers directory counters split temp buffer D R dst host)
    (idle : ∀ w : Fin 9, ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host w idleCopies[j.val].2 (idleDirectoryIndex (w,j))) :
    InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host (nodeProgram.take 19) := by
  have start : InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host (nodeProgram.take 7) := by
    have build := preparedWideSeven blocks registers directory counters split idleSource temp buffer D R dst host (active 0) (active 1) (active 2) idle
    intro cap caller regs fields count bank r cut reset unique so bo sb
    obtain ⟨H,fan,parent,src,F,body,code,cost,bound,fs,ps,fp,run⟩ := build cap unique so bo sb
    refine ⟨H,fan,parent,src,F,body,code,cost,bound,fs,ps,fp,?_⟩
    intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec
    exact run localRate leafRate localRoom leafRoom p pos rows align off wide (fun stage _ => rec stage) (fun w _ => idleRec w)
  let step := appendStageWindowBridge blocks registers directory counters split idleSource temp buffer D R dst host
  have a := step _ 3 2 1 2 (by simp [nodeProgram]) start (active 3) (idle 2)
  have b := step _ 4 3 1 2 (by simp [nodeProgram]) a (active 4) (idle 3)
  have c := step _ 5 4 2 3 (by simp [nodeProgram]) b (active 5) (idle 4)
  have last := step _ 6 5 2 3 (by simp [nodeProgram]) c (active 6) (idle 5)
  exact last

end IntegerMultBounds.MathlibTM2.M6.BitNode
