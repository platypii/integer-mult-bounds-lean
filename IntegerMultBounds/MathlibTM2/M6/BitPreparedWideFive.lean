module

public import IntegerMultBounds.MathlibTM2.M6.BitWideProgramJoin
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedWidePrefix
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance wideFiveNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- The first five entries of the selected node schedule on one owner bank. -/
theorem preparedWideFive {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (first : WideStageOn blocks 0 registers directory counters split temp buffer D R dst host)
    (second : WideStageOn blocks 1 registers directory counters split temp buffer D R dst host)
    (third : WideStageOn blocks 2 registers directory counters split temp buffer D R dst host)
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
      (∀ stage ∈ ([0,1,2] : List (Fin 9)), ∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child stage phase j i).val]*(p.w+1)) →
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
      WideProgramRun machine program live control source V
        (fun C S => MoveControls p r fields cut count (caller temp) (caller buffer) C ∧
          ∀ i, S.R i = sweepSeedWords p i.succ)
        (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
          flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)))
        (nodeProgram.take 5) (cost p+((nodeProgram.take 5).map (wideChildBill time)).sum) := by
  have left := preparedWidePrefix blocks registers directory counters split idleSource temp buffer D R dst host first second installed
  have right := preparedWideStage blocks 2 registers directory counters split temp buffer D R dst host third
  intro room caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨m,x,c,s,_,_,A,f,ac,L,lb,xs,cs,_,xc,_,_,runL⟩ := left room unique so bo sb
  obtain ⟨n,y,d,t,_,B,g,bc,M,mb,yt,dt,_,yd,_,_,runR⟩ := right ((stageStates_le 2).trans room)
  obtain ⟨place,join⟩ := wideProgramJoin x c s y d t xc xs cs yd yt dt f g ac bc
  let front := Fin.castAddEmb n (n := m)
  refine ⟨_,x.trans front,c.trans front,s.trans front,A ⊕ B,Sum.elim (fun k => embProg front Sum.inl (f k)) (fun k => embProg place Sum.inr (g k)),(embProg front Sum.inl ac).seq (embProg place Sum.inr bc),fun p => L p+M p+8*p.root.width.size,
    ?_,fun i j => front.injective.ne (xs i j),fun i j => front.injective.ne (cs i j),
    fun i j => front.injective.ne (xc i j),?_⟩
  · obtain ⟨C,h⟩ := lb
    obtain ⟨E,k⟩ := mb
    refine ⟨C+E+142,fun p => ?_⟩
    have dim := p.remainderSetup_le 1
    have bound : 8*p.root.width.size ≤ 142*p.cells := by omega
    have volume : (p.cells : ℝ) ≤ p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
    have digit := (Nat.cast_le (α := ℝ)).mpr bound
    rw [Nat.cast_mul,Nat.cast_mul] at digit
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,add_mul,add_mul]
    exact add_le_add (add_le_add (h p) (k p)) (digit.trans (mul_le_mul_of_nonneg_left volume (by positivity)))
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec
  let before := ((nodeProgram.take 4).map (wideChildBill time)).sum
  let after := wideChildBill time (.stage 2)
  have pieces : nodeProgram.take 5 = nodeProgram.take 4 ++ [.stage 2] := rfl
  have total : ((nodeProgram.take 5).map (wideChildBill time)).sum = before+after := by
    rw [pieces,List.map_append,List.sum_append]
    simp [before,after]
  rw [total,pieces]
  change WideProgramRun _ _ _ _ _ _ _ _ _ (L p+M p+8*p.root.width.size+(before+after))
  rw [show L p+M p+8*p.root.width.size+(before+after) = (L p+before)+(M p+8*p.root.width.size+after) by omega]
  apply join
  · intro P P' S S' same words h
    exact ⟨h.1.restore (fun j _ => same j),fun i => (words i).2.trans (h.2 i)⟩
  · intro data u S live stock h free
    obtain ⟨z,F,n,out,exec,user,paid,ready,compact,cp,sp,_,act⟩ :=
      runL localRate leafRate localRoom leafRoom p pos rows align off wide (fun i hi => rec i (List.mem_append_left [2] hi)) idleRec data u S live stock h.1 h.2 free
    exact ⟨z,F,n,out,exec,user,paid,ready,compact,cp,sp,fun _ ⟨j,eq⟩ => eq ▸ act j⟩
  · intro data u S live stock h free
    obtain ⟨z,F,n,out,exec,user,paid,ready,compact,cp,sp,_,_,_,act⟩ :=
      runR localRate leafRate localRoom leafRoom p pos rows align off (by omega) (rec 2 (by simp)) data u S live stock h.1 h.2 free
    have digits := h.1.stop
    change S.R (d cut) = _ at digits
    rw [digits,length_binSyms] at paid
    exact ⟨z,F,n,out,exec,user,paid,ready,compact,cp,sp,fun _ ⟨j,eq⟩ => eq ▸ act j⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
