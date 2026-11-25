module

public import IntegerMultBounds.MathlibTM2.M6.BitPreparedLastStages

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589.Nine
open Shared50ModularControl (prime)

local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩
noncomputable local instance wideEndpointNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

theorem packedOutputOfNodeReads {w W : ℕ}
    (x y : Fin 142081 → Fin ((prime^w)^128*W) → ZMod 2)
    (reads : ∀ j : Fin W, let addr := fun z => flatWindowEquiv w W (windowState w z,j)
      readRoles addr y = runPieces nodeProgram (readRoles addr x)) :
    packedChildOutput w ((prime^w)^128*W) x y := by
  intro lane child width size
  let roles := (Fintype.equivFin Role).trans (finCongr card_role)
  obtain ⟨r,rfl⟩ := roles.surjective lane
  apply funext
  change ∀ k, y (sweepRoleTape r) _ = _
  apply (flatNodeOutput_iff rfl child width (packedChildPosition child size) (fun _ => rfl) _ _).2
  intro i
  obtain ⟨⟨s,j⟩,rfl⟩ := (flatWindowEquiv w W).surjective i
  have swapped := modularEndpoint r (fun _ v => flatWindowEquiv w W (v,j)) x y (reads j) s
  have transposed := flatNodeTranspose (x (sweepRoleTape r))
    (s.1 ∘ stageAxis.symm) (s.2 ∘ stageAxis.symm) j
  rw [flatWindowEquiv_fields]
  exact (by simpa only [flatWindowEquiv_fields,sweepRoleTape_eq,Fin.cast_refl,id_eq] using swapped :
    y (sweepRoleTape r) _ = x (sweepRoleTape r) _).trans transposed.symm

/-- A single threshold pays for record initialization, the owner copy, and the
two call steps, with the same coefficient for every scheduled child. -/
theorem wideRecordPrice_le (p : CutoffNodeInput) (entry work : ℕ) (C D R : ℝ)
    (localBound : (work : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau))
    (room : max 0 C+((entry+21 : ℕ) : ℝ)+1 ≤ D) :
    let fuel := p.depth-(p.path.length+1)
    let time := fun i : ℕ => if h : i < nodeChildren5.length then
      cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node ⟨i,h⟩) else 0
    entry*p.cells+(work+(nodeProgram.map (wideChildBill time)).sum+(142081*(10*p.cells+10)+1))+2 ≤
      ⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊+
        ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i) := by
  intro fuel time
  let K := ((entry+21 : ℕ) : ℝ)
  let scale := (volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau
  let reserve := entry*p.cells+(142081*(10*p.cells+10)+1)+2
  have vol : (volume prime p.node : ℝ) ≤ scale := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ p.node.width by rw [p.width]; omega)) M8.Machine.BudgetBound.exponent_range.1.le)
  have saved : (reserve : ℝ) ≤ K*scale :=
    (Nat.cast_le.mpr (recordEntryBound p entry)).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg _))
  have share := p.cells_share
  have cells : (p.cells : ℝ) ≤ volume prime p.node := by exact_mod_cast (by omega : p.cells ≤ volume prime p.node)
  have width : ((p.w+1 : ℕ) : ℝ) ≤ p.node.width := by exact_mod_cast (by rw [p.width]; omega : p.w+1 ≤ p.node.width)
  have localWork : (work : ℝ) ≤ max 0 C*scale := localBound.trans
    (mul_le_mul (le_max_right _ _) (mul_le_mul cells
      (Real.rpow_le_rpow (by positivity) width M8.Machine.BudgetBound.exponent_range.1.le) (by positivity) (by positivity))
      (by positivity) (le_max_left _ _))
  have joint : work+reserve ≤ ⌊(D-1)*scale⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    apply (add_le_add localWork saved).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by dsimp [scale]; positivity)
  rw [wideChildBill_sum]
  have directory i : time (Fin.val (n := nodeChildren5.length) i) =
      cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i) := dite_eq_left i.isLt
  simp only [directory]
  apply le_trans _ (Nat.add_le_add_right joint _)
  apply le_of_eq
  dsimp only [reserve]
  ac_rfl

/-- Materialize the completed wide node in the packed rows consumed by its caller. -/
theorem packedWideNode {T Q b c : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (program : Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T)
    (parent : Fin b ↪ Fin T) (source : Fin c ↪ Fin T) :
    let place := SweepFile.Exit.chart 0 T
    let host := fun f => embProg place id (body f)
    ∃ code, ∀ (p : CutoffNodeInput) ready (seed : Stacks T prime) price,
      (∀ S : Stacks T prime, (∀ j, (∀ i, fan i ≠ j) → S.L j = seed.L j ∧ S.R j = seed.R j) →
        ready (embStk parent S) (embStk source S) ∧
          ∀ j, (∀ i, fan i ≠ j) → (∀ i, parent i ≠ j) → (∀ i, source i ≠ j) → S.L j = [] ∧ S.R j = []) →
      WideProgramRun body program fan parent source p.cells ready
        (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
          flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j))) nodeProgram price →
      PackedPieceHandoffWithCharge cleanupWeight p.cells (packedChildOutput (p.w+1) p.cells)
        host code (fan.trans place) (returnedFan fan) (flatStageSeed seed) (price+(142081*(10*p.cells+10)+1)) := by
  intro place host
  obtain ⟨code,copy⟩ := flatWordStageWithSeedCharge fan body program
  refine ⟨code,?_⟩
  intro p ready seed price initial run
  apply copy
  intro x u S words fresh
  obtain ⟨headers,free⟩ := initial S fresh
  obtain ⟨z,F,n,y,exec,user,paid,out,_,_,_,act⟩ := run x u S words.helperFan (fun i => by
    simp [cleanupWeight,words.left i,words.right i]) headers free
  exact ⟨z,F,n,y,exec,paid,user,out,packedOutputOfNodeReads x y (fun j => act _ ⟨j,rfl⟩)⟩

/-- The worker starts with the parent controls and the nine saved source words. -/
noncomputable def wideWorkerSeed {T b : ℕ} (parent : Fin b ↪ Fin T) (source : Fin 9 ↪ Fin T)
    (p : CutoffNodeInput) (C : Stacks b prime) : Stacks T prime :=
  ⟨[],[],Function.extend parent C.L (fun _ => []),
    Function.extend parent C.R (Function.extend source (fun i => sweepSeedWords p i.succ) (fun _ => []))⟩

/-- A loaded worker agrees with its flat entry image on every tape outside the live fan. -/
theorem wideWorkerSeed_loaded {T b : ℕ} (fan : Fin (142081+2) ↪ Fin T) (parent : Fin b ↪ Fin T)
    (source : Fin 9 ↪ Fin T) (p : CutoffNodeInput) (S : Stacks (SweepFile.Exit.size 0 T) prime) :
    let place := SweepFile.Exit.chart 0 T
    let controls := embStk (parent.trans place) S
    (∀ i, S.L (place (source i)) = [] ∧ S.R (place (source i)) = sweepSeedWords p i.succ) →
    (∀ j, (∀ i, place (fan i) ≠ j) → (∀ i, place (parent i) ≠ j) → (∀ i, place (source i) ≠ j) →
      S.L j = [] ∧ S.R j = []) →
    ∀ j, (∀ i, place (fan i) ≠ j) →
      let seed := flatStageSeed (wideWorkerSeed parent source p controls)
      S.L j = seed.L j ∧ S.R j = seed.R j := by
  classical
  intro place controls loaded free j outside
  dsimp only [place] at *
  by_cases placed : ∃ k, SweepFile.Exit.chart 0 T k = j
  · obtain ⟨k,rfl⟩ := placed
    simp only [flatStageSeed,wideWorkerSeed,(SweepFile.Exit.chart 0 T).injective.extend_apply]
    by_cases inherited : ∃ i, parent i = k
    · obtain ⟨i,rfl⟩ := inherited
      simp only [parent.injective.extend_apply]
      exact ⟨rfl,rfl⟩
    · rw [Function.extend_apply' _ _ _ inherited,Function.extend_apply' _ _ _ inherited]
      by_cases saved : ∃ i, source i = k
      · obtain ⟨i,rfl⟩ := saved
        simpa only [source.injective.extend_apply] using loaded i
      · rw [Function.extend_apply' _ _ _ saved]
        exact free _ outside (fun i => place.injective.ne (not_exists.mp inherited i))
          (fun i => place.injective.ne (not_exists.mp saved i))
  · simpa only [flatStageSeed,Function.extend_apply' _ _ _ placed] using
      free j outside (fun i => not_exists.mp placed _) (fun i => not_exists.mp placed _)

/-- Place the initialized parent registers and nine source words on the worker's
physical tapes. All remaining private tapes start empty. -/
theorem packedWideNodeFromControls {T Q b : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (program : Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T)
    (parent : Fin b ↪ Fin T) (source : Fin 9 ↪ Fin T)
    (fp : ∀ i j, fan i ≠ parent j) (fs : ∀ i j, fan i ≠ source j) (ps : ∀ i j, parent i ≠ source j)
    (r : Fin 38 ↪ Fin b) (fields : Fin 6 → Fin b) (cut : Fin b)
    (count : Fin 9 ↪ Fin b) (tmp buf : Fin b) :
    let place := SweepFile.Exit.chart 0 T
    let host := fun f => embProg place id (body f)
    ∃ code, ∀ (p : CutoffNodeInput) (C : Stacks b prime),
      MoveControls p r fields cut count tmp buf C →
      ∀ price,
        WideProgramRun body program fan parent source p.cells
          (fun D S => MoveControls p r fields cut count tmp buf D ∧ ∀ i, S.R i = sweepSeedWords p i.succ)
          (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
            flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j))) nodeProgram price →
        PackedPieceHandoffWithCharge cleanupWeight p.cells (packedChildOutput (p.w+1) p.cells)
          host code (fan.trans place) (returnedFan fan) (flatStageSeed (wideWorkerSeed parent source p C)) (price+(142081*(10*p.cells+10)+1)) := by
  classical
  intro place host
  obtain ⟨code,pack⟩ := packedWideNode body program fan parent source
  refine ⟨code,?_⟩
  intro p C controls
  intro price run
  apply pack p _ (wideWorkerSeed parent source p C) price _ run
  intro S matchSeed
  have atParent j := matchSeed _ (fun i => fp i j)
  have atSource j := matchSeed _ (fun i => fs i j)
  refine ⟨⟨controls.restore (fun j _ => by
    simpa only [wideWorkerSeed,embStk,Function.comp_apply,parent.injective.extend_apply] using atParent j),?_⟩,?_⟩
  · intro j
    simpa only [wideWorkerSeed,embStk,Function.comp_apply,Function.extend_apply' _ _ _ (not_exists.mpr (fun i => ps i j)),
      source.injective.extend_apply] using (atSource j).2
  · intro j away offParent offSource
    simpa only [wideWorkerSeed,Function.extend_apply' _ _ _ (not_exists.mpr offParent),
      Function.extend_apply' _ _ _ (not_exists.mpr offSource)] using matchSeed j away

end IntegerMultBounds.MathlibTM2.M6.BitNode
