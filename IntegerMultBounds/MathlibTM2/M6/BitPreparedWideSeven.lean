module

public import IntegerMultBounds.MathlibTM2.M6.BitWideProgramBridge
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedWideSix
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance wideSevenNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- The first seven entries of the selected node schedule on one owner bank. -/
theorem preparedWideSeven {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (first : WideStageOn blocks 0 registers directory counters split temp buffer D R dst host)
    (second : WideStageOn blocks 1 registers directory counters split temp buffer D R dst host)
    (third : WideStageOn blocks 2 registers directory counters split temp buffer D R dst host)
    (installed : ∀ w : Fin 9, ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host w idleCopies[j.val].2 (idleDirectoryIndex (w,j))) :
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
      let idx (w : Fin 9) (j : Fin idleCopies.length) := idleDirectoryIndex (w,j)
      (∀ w ∈ ([0,1] : List (Fin 9)), ∀ j, 4096*p.cutoff < 49*(nodeChildren5[(idx w j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) localRate leafRate p (idx w j)) →
      WideProgramRun machine program live control source V
        (fun C S => MoveControls p r fields cut count (caller temp) (caller buffer) C ∧
          ∀ i, S.R i = sweepSeedWords p i.succ)
        (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
          flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)))
        (nodeProgram.take 7) (cost p+((nodeProgram.take 7).map (wideChildBill time)).sum) := by
  have build := preparedWideSix blocks registers directory counters split idleSource temp buffer D R dst host first second third installed
  have worker := wideProgramBridge (.bridge 0 1) (by simp [nodeProgram]) (Or.inl ⟨0,1,rfl⟩)
  have needed : worker.choose ≤ wideNodeStates := (le_max_right ..).trans (bankStates_le (.bridge 0 1) (by simp [nodeProgram]) (Or.inl ⟨0,1,rfl⟩))
  intro room caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨H,fan,parent,source,F,body,prog,L,bound,fs,ps,fp,run⟩ := build
    room unique so bo sb
  obtain ⟨code,rate,finish⟩ := worker.choose_spec body prog fan parent source fp fs (needed.trans room)
  let front := Fin.castAddEmb 2 (n := H)
  refine ⟨_,fan.trans front,parent.trans front,source.trans front,F,fun f => embProg front id (body f),code,
    fun p => L p+rate*p.cells,?_,fun i j => front.injective.ne (fs i j),fun i j => front.injective.ne (ps i j),
    fun i j => front.injective.ne (fp i j),?_⟩
  · obtain ⟨C,h⟩ := bound
    refine ⟨C+rate,fun p => ?_⟩
    have volume : (p.cells : ℝ) ≤ p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
    rw [Nat.cast_add,Nat.cast_mul,add_mul]
    exact add_le_add (h p) (mul_le_mul_of_nonneg_left volume (Nat.cast_nonneg _))
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec
  have pieces : nodeProgram.take 7 = nodeProgram.take 6 ++ [.bridge 0 1] := rfl
  have total : ((nodeProgram.take 7).map (wideChildBill time)).sum = ((nodeProgram.take 6).map (wideChildBill time)).sum := by
    rw [pieces,List.map_append,List.sum_append]
    exact Nat.add_zero _
  rw [total,pieces,Nat.add_right_comm]
  apply finish
  · have := p.remainderSetup_le 1
    change 0 < p.cells
    omega
  · exact run localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec

end IntegerMultBounds.MathlibTM2.M6.BitNode
