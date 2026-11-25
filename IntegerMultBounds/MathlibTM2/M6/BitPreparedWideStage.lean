module

public import IntegerMultBounds.MathlibTM2.M6.BitFlatWideStage
public import IntegerMultBounds.MathlibTM2.M6.BitWideStageLayout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance preparedStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- The state requirement depends only on the stage, before the host is chosen. -/
noncomputable def preparedWideStates (stage : Fin 9) : ℕ :=
  max (flatWideStates stage) ((fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080))

/-- Prepare and execute the installed stage from the live parent and nine source words. -/
theorem preparedWideStage {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (installed : WideStageOn blocks stage registers directory counters split temp buffer D R dst host) :
    preparedWideStates stage ≤ Q →
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ (H : ℕ) (live : Fin (142081+2) ↪ Fin H) (control : Fin (T+N) ↪ Fin H)
      (source : Fin 9 ↪ Fin H) (flat : Fin 6 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧ (∀ i j, source i ≠ flat j) ∧
      (∀ i j, live i ≠ control j) ∧ (∀ i j, live i ≠ flat j) ∧ (∀ i j, control i ≠ flat j) ∧
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun phase j => stagePhaseChild stage phase (invocationPart j)
      p.cutoff < p.w+1 →
      (∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child phase j i)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let price :=
        ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan live x S →
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        MoveControls p r fields cut count (caller temp) (caller buffer) (embStk control S) →
        (∀ i, S.R (source i) = sweepSeedWords p i.succ) →
        (∀ l, (∀ i, live i ≠ l) → (∀ i, control i ≠ l) → (∀ i, source i ≠ l) →
          S.L l = [] ∧ S.R l = []) →
        ∃ z G t y, Exec machine program (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (cost p+8*(S.R (control cut)).length+price) ∧ HelperFan live y G ∧
          (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (G.L j) (G.R j) ≤ 2*V+4) ∧
          (∀ j, G.L (control j) = S.L (control j) ∧ G.R (control j) = S.R (control j)) ∧
          (∀ j, G.L (source j) = S.L (source j) ∧ G.R (source j) = S.R (source j)) ∧
          (∀ l, (∀ i, live i ≠ l) → (∀ i, control i ≠ l) → (∀ i, source i ≠ l) → (∀ i, flat i ≠ l) →
            G.L l = S.L l ∧ G.R l = S.R l) ∧
          (∀ i : Fin 4, G.R (flat (i.castAdd 2)) = stageChartWords (p.w+1) (p.idleWidth*142080) false i) ∧
          (∀ i : Fin 2, G.R (flat (i.natAdd 4)) = []) ∧
          ∀ j : Fin (p.idleWidth*142080),
            let addr := fun v =>
              flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)
            readRoles addr y = (Piece.stage stage).run (readRoles addr x) := by
  obtain ⟨K,E,Rt,install⟩ := flatWideStage blocks stage registers directory counters split temp buffer D R dst host installed
  let hdr := (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)
  intro cap caller regs fields count bank r cut
  obtain ⟨Z,fan,external,parent,F,body,work,bound,fp,fe,ep,compile⟩ := install ((le_max_left ..).trans cap)
  let B := rowSwapBlock.tapes+35
  let low := chartBanks (80+((Z+273)+LeafCore.small)) B B
  let A := (((80+((Z+273)+LeafCore.small))+B)+B)+6
  let high := chartBanks (A+(24+K)) (B+E) (Rt+9)
  let mid := (Fin.natAddEmb 80).trans low.work
  let front := (Fin.castAddEmb (24+K) (n := A)).trans high.work
  let group := low.work.trans front
  let placed := (Fin.natAddEmb 80).trans group
  let base := ((Fin.castAddEmb 273 (n := Z)).trans (Fin.castAddEmb LeafCore.small)).trans placed
  let live := fan.trans base
  let control := parent.trans base
  let dims := external.trans base
  let archive := (archiveSetupPlacement 80 Z LeafCore.small).trans group
  let inner := low.chart.trans front
  let source := (Fin.natAddEmb Rt (m := 9)).trans high.leave
  let ret := (Fin.castAddEmb 9 (n := Rt)).trans high.leave
  obtain ⟨worker,rate,coreRate,enterRate,leaveRate,run⟩ := compile mid low.enter low.leave low.chart
    (Nat.le_refl _) (fun i j => low.enterWork i _) (fun i j => low.leaveWork i _) (fun i j => low.chartWork i _)
    low.enterChart low.leaveChart low.leaveEnter high.work high.enter ret high.chart high.enterWork
    (fun i j => high.leaveWork _ j) (fun i j => high.leaveEnter _ j) high.chartWork high.enterChart
    (fun i j => high.leaveChart _ j)
  let machine := fun f => embProg high.work id (embProg (mid.trans (Fin.castAddEmb (24+K))) id (body f))
  have sourceOff i j : source i ≠ high.work j := high.leaveWork _ _
  obtain ⟨prepare,setupRate,setup⟩ := setupWideStageLayout (L := LeafCore.small) (B := B) (K := K)
    (E := B+E) (R := Rt+9) external parent ep r fields cut count (caller temp) (caller buffer)
    machine source (fun i j => (sourceOff j _).symm) ((le_max_right ..).trans cap)
  classical
  let H := (((A+(24+K)+(B+E))+(Rt+9))+6)
  let saved (l : Fin H) := l ∈ Set.range live ∨ l ∈ Set.range control ∨ l ∈ Set.range source ∨ l ∈ Set.range high.chart
  let slots := (Fintype.equivFin {l // saved l}).symm.toEmbedding.trans (Function.Embedding.subtype saved)
  have atSlot (l : Fin H) (h : saved l) : slots (Fintype.equivFin _ ⟨l,h⟩) = l := by simp [slots]
  obtain ⟨release,clear⟩ := releaseWindowBank machine (Function.Embedding.refl _) slots
  let cost (p : CutoffNodeInput) := setupRate*p.cells+6+
    ⌈enterRate*p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+
    (rate*p.cells+coreRate*LeafCore.coreCost p.cells (p.w+1)+work p)+
    ⌈leaveRate*p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+
    2*(142081*(2*p.cells+4+14*p.cells+19)+1)+4*H+1
  refine ⟨_,live,control,source,high.chart,F,machine,(prepare.seq worker).seq release,cost,?_,
    fun i j => (sourceOff j _).symm,fun i j => (sourceOff j _).symm,fun i j => high.leaveChart _ _,
    fun i j => base.injective.ne (fp i j),fun i j => (high.chartWork j _).symm,
    fun i j => (high.chartWork j _).symm,?_⟩
  · obtain ⟨C,localCost⟩ := packedStageCost_bound (setupRate+rate+12000000+4*H+1) coreRate enterRate leaveRate
    obtain ⟨M,baseCost⟩ := bound
    refine ⟨C+M,?_⟩
    intro p
    have pos : 0 < p.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
      (Nat.mul_pos p.idlePositive (by decide))
    have h := localCost (p.w+1) p.cells (Nat.succ_pos _) pos
    rw [add_mul]
    apply le_trans _ (add_le_add h (baseCost p))
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    dsimp only [cost]
    rw [← mul_assoc enterRate]
    generalize LeafCore.coreCost p.cells (p.w+1) = core
    generalize ⌈enterRate*p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊ = x
    generalize ⌈leaveRate*p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊ = y
    generalize p.cells = v at *
    nlinarith only [Nat.zero_le ((setupRate+rate+12000000+4*H+1)*v*coreRate),Nat.mul_le_mul_left (4*H) (show 1 ≤ v from pos),pos]
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide recurse V time price x u S rep weight controls words empty
  have ar i j : archive i ≠ base j := group.injective.ne ((archiveSetupPlacement_frame i).1 j)
  have flatFree j := empty (high.chart j) (fun i => (high.chartWork j _).symm)
    (fun i => (high.chartWork j _).symm) (fun i => high.leaveChart _ _)
  have innerFree j := empty (inner j) (fun i => front.injective.ne (low.chartWork j _).symm)
    (fun i => front.injective.ne (low.chartWork j _).symm) (fun i => sourceOff i _)
  have dimsFree j := empty (dims j) (fun i => base.injective.ne (fe i j))
    (fun i => base.injective.ne (ep j i).symm) (fun i => sourceOff i _)
  obtain ⟨v,D,n,start,user,paid,headers,onBase,onLeaf,frame⟩ := setup p u S words
    (fun j => empty _ (fun i => (ar j _).symm) (fun i => (ar j _).symm) (fun i => sourceOff i _))
    controls (fun i => (flatFree i).2) (fun i => (innerFree i).2) (fun i => (dimsFree i).2)
  have fanKept i := onBase (fan i) (fun j => (fe i j).symm)
  have ready : HelperFan live x D := by
    intro i z
    have h : D.L (live i) = S.L (live i) ∧ D.R (live i) = S.R (live i) := fanKept i
    simpa only [embStk,Function.comp_apply,h.1,h.2] using rep i z
  have tempFree (j : Fin 2) (i : Fin 4) : i.castAdd 2 ≠ j.natAdd 4 := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = 4+j.val at h
    omega
  have flatKept j := frame (high.chart (j.natAdd 4)) (fun _ => (high.chartWork _ _).symm)
    (fun i => high.chart.injective.ne (tempFree j i)) (fun _ => (high.chartWork _ _).symm)
    (fun _ => (high.chartWork _ _).symm) (high.chartWork _ _).symm
  have innerKept j := frame (inner (j.natAdd 4)) (fun _ => front.injective.ne (low.chartWork _ _).symm)
    (fun _ => high.chartWork _ _) (fun i => inner.injective.ne (tempFree j i))
    (fun _ => front.injective.ne (low.chartWork _ _).symm) (front.injective.ne (low.chartWork _ _).symm)
  have leafOff (j : Fin LeafCore.small) (i : Fin Z) : base i ≠ placed (j.natAdd (Z+273)) := by
    intro eq
    have h := congrArg Fin.val (placed.injective eq)
    change i.val = Z+273+j.val at h
    omega
  have frameFree l (a : ∀ i, archive i ≠ l) (b : ∀ i, high.chart i ≠ l) (c : ∀ i, inner i ≠ l)
      (d : ∀ i, base i ≠ l) (s : ∀ i, source i ≠ l) : D.L l = [] ∧ D.R l = [] := by
    have kept := frame l a (fun _ => b _) (fun _ => c _) (fun _ => d _) (d _)
    have vacant := empty l (fun _ => d _) (fun _ => d _) s
    exact ⟨kept.1.trans vacant.1,kept.2.trans vacant.2⟩
  have auxiliary l (g : ∀ j, low.work j ≠ l) (c : ∀ j, low.chart j ≠ l) :=
    frameFree (front l) (fun _ => front.injective.ne (g _)) (fun _ => high.chartWork _ _)
      (fun _ => front.injective.ne (c _)) (fun _ => front.injective.ne (g _)) (fun _ => sourceOff _ _)
  have upper (j : Fin (24+K)) (l : Fin A) : front l ≠ high.work (j.natAdd A) := by
    intro eq
    have v := congrArg Fin.val (high.work.injective eq)
    change l.val = A+j.val at v
    omega
  have saved4 := frame (dims 4) (fun i => ar i _) (fun i => high.chartWork _ _)
    (fun i => front.injective.ne (low.chartWork _ _))
    (fun i => dims.injective.ne (by fin_cases i <;> decide)) (dims.injective.ne (by decide))
  obtain ⟨z,G,m,y,finish,last,bill,out,bounded,parentKept,extKept,action⟩ := run localRate leafRate localRoom leafRoom p pos rows align off wide recurse x v D headers
    (fun j => by
      have h := onLeaf j
      have k := empty _ (fun i => leafOff j _) (fun i => leafOff j _) (fun i => sourceOff i _)
      exact ⟨h.1.trans k.1,h.2.trans k.2⟩)
    (saved4.1.trans (dimsFree 4).1)
    (fun j owner par ext => by
      have h := onBase j ext
      have k := empty _ (fun i => base.injective.ne (owner i)) (fun i => base.injective.ne (par i)) (fun i => sourceOff i _)
      exact ⟨h.1.trans k.1,h.2.trans k.2⟩)
    ((innerKept 0).2.trans (innerFree 4).2) ((innerKept 1).2.trans (innerFree 5).2)
    (fun i _ => auxiliary _ (fun j => (low.enterWork i j).symm) (fun j => (low.enterChart i j).symm))
    (fun i _ => auxiliary _ (fun j => (low.leaveWork i j).symm) (fun j => (low.leaveChart i j).symm))
    (fun j => frameFree _ (fun i => upper j _) (fun i => high.chartWork _ _) (fun i => upper j _)
      (fun i => upper j _) (fun i => sourceOff i _)) ready
    (fun i => by
      have h := fanKept (i.castAdd 2)
      change cleanupWeight (D.L (base _)) (D.R (base _)) ≤ _
      rw [h.1,h.2]
      exact weight i)
    ((flatKept 0).1.trans (flatFree 4).1) ((flatKept 0).2.trans (flatFree 4).2) ((flatKept 1).2.trans (flatFree 5).2)
    (fun j => frameFree _ (fun _ => (high.enterWork _ _).symm) (fun _ => (high.enterChart _ _).symm)
      (fun _ => (high.enterWork _ _).symm) (fun _ => (high.enterWork _ _).symm) (fun _ => high.leaveEnter _ _))
    (fun j => frameFree _ (fun _ => (high.leaveWork _ _).symm) (fun _ => (high.leaveChart _ _).symm)
      (fun _ => (high.leaveWork _ _).symm) (fun _ => (high.leaveWork _ _).symm) (fun i eq => by
        have h := congrArg Fin.val (high.leave.injective eq)
        change Rt+i.val = j.val at h
        omega))
  have joint := paid.seq bill
  obtain ⟨q',G',k,finishClear,lastClear,charged,same,cleared⟩ := clear z S G _ _ joint
    (fun l away => by
      have miss : ¬ saved l := fun h => away _ (atSlot l h)
      exact empty l (fun i e => miss (Or.inl ⟨i,e⟩)) (fun i e => miss (Or.inr (Or.inl ⟨i,e⟩)))
        (fun i e => miss (Or.inr (Or.inr (Or.inl ⟨i,e⟩)))))
    (fun l away => False.elim (away l rfl))
  have retain l (h : saved l) : G'.L l = G.L l ∧ G'.R l = G.R l := by
    have g := same (Fintype.equivFin _ ⟨l,h⟩)
    simpa only [Function.Embedding.refl_apply,atSlot l h] using g
  have keptFan i := retain (live i) (Or.inl ⟨i,rfl⟩)
  have keptFlat i := retain (high.chart i) (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))
  refine ⟨q',G',_,y,(start.seq finish).seq finishClear,lastClear.trans (last.trans user),?_,?_,?_,?_,?_,?_,?_,?_,action⟩
  · intro js nd
    apply (charged js nd).trans
    apply Nat.add_le_add_left
    dsimp only [cost,price,V,time]
    change _+_+4*H+1 ≤ _
    have cutEq : S.R (base (parent cut)) = S.R (control cut) := rfl
    change setupRate*p.cells+8*(S.R (base (parent cut))).length+6+_+4*H+1 ≤ _
    rw [cutEq]
    omega
  · intro i v
    simpa only [embStk,Function.comp_apply,(keptFan i).1,(keptFan i).2] using (show HelperFan live y G from out) i v
  · intro i
    dsimp only
    rw [(keptFan _).1,(keptFan _).2]
    exact bounded i
  · intro j
    have h := onBase (parent j) (fun i => ep i j)
    have k := retain (control j) (Or.inr (Or.inl ⟨j,rfl⟩))
    exact ⟨k.1.trans ((parentKept j).1.trans h.1),k.2.trans ((parentKept j).2.trans h.2)⟩
  · intro j
    have h := frame (source j) (fun _ => (sourceOff j _).symm) (fun _ => (high.leaveChart _ _).symm)
      (fun _ => (sourceOff j _).symm) (fun _ => (sourceOff j _).symm) (sourceOff j _).symm
    have k := extKept _ (fun _ => (sourceOff j _).symm) (fun _ => (high.leaveEnter _ _).symm)
    have b := retain (source j) (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩)))
    exact ⟨b.1.trans (k.1.trans h.1),b.2.trans (k.2.trans h.2)⟩
  · intro l a b c d
    apply cleared
    intro i e
    have member : saved l := e ▸ ((Fintype.equivFin {l // saved l}).symm i).property
    rcases member with ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩ | ⟨j,h⟩
    · exact a j h
    · exact b j h
    · exact c j h
    · exact d j h
  · intro i
    apply (keptFlat _).2.trans
    exact (extKept _ (fun _ => (high.chartWork _ _).symm) (fun _ => high.enterChart _ _)).2.trans (headers.flatWords i)
  · intro i
    apply (keptFlat _).2.trans
    exact (extKept _ (fun _ => (high.chartWork _ _).symm) (fun _ => high.enterChart _ _)).2.trans
      ((flatKept i).2.trans (flatFree _).2)

end IntegerMultBounds.MathlibTM2.M6.BitNode
