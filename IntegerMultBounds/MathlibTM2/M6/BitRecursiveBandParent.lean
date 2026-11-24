module

public import IntegerMultBounds.MathlibTM2.M6.BitBandPackedStage
public import IntegerMultBounds.MathlibTM2.M6.BitCompactBandParent
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Certificates.PR589 RecursiveInterchangeLayout
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- After six scheduled calls from the first recursive band, an aligned
descendant is in the band already served by the cutoff machine. -/
theorem recursiveBandDescendant (p c : CutoffNodeInput)
    (band : 49*(p.w+1) ≤ 64*p.cutoff) (path : List (Fin nodeChildren5.length))
    (length : path.length = 6) (node : c.node = path.foldl (scheduledChild prime) p.node)
    (cutoff : c.cutoff = p.cutoff) : 7*(c.w+1) ≤ c.cutoff := by
  have shrink := scheduledPath_width_le prime p.node path
  rw [length,← node,c.width,p.width] at shrink
  rw [cutoff]
  omega

/-- Eleven levels suffice to evaluate the entire first recursive band budget. -/
theorem recursiveBandBudget (p : CutoffNodeInput) (band : 49*(p.w+1) ≤ 64*p.cutoff)
    (D rate : ℝ) (fuel : ℕ) :
    cutoffTreeBudget D rate p.cutoff fuel p.node =
      cutoffTreeBudget D rate p.cutoff (min fuel 11) p.node := by
  apply cutoffTreeBudget_prune
  intro path length
  apply Nat.le_of_not_gt
  intro active
  have short := scheduledPath_length_lt prime p.node 11 p.cutoff (by rw [p.width]; omega) path active
  omega

/-- Local stage work at a fixed atom width and stage volume. -/
noncomputable def recursiveBandStageWork (r k : ℕ) (chart : ℝ) (setup : ℕ)
    (base swaps : StageRun → ℕ) (pack : ℝ) (w V : ℕ) : ℕ :=
  r*V+k*LeafCore.coreCost V w+⌈pack*((V : ℝ)*(w : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
    setup*V+(stageRuns.map (fun j => (base j+swaps j*swapVolumeRate (w-1))*V)).sum+
    ⌈chart*V*(w : ℝ)^M8.Machine.BudgetBound.tau⌉₊+(142081*(12*V+14)+1)

/-- The execution price contains exactly one recursive budget per stage directory entry. -/
theorem packedBandPrice_eq (n : Fin 9) (D R : ℝ) (r k : ℕ) (chart : ℝ) (setup : ℕ)
    (base swaps : StageRun → ℕ) (pack : ℝ) (p : CutoffNodeInput) :
    let price := fun i : ℕ => if h : i < nodeChildren5.length then
      cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
    packedBandPrice n D R r k chart setup base swaps pack p =
      recursiveBandStageWork r k chart setup base swaps pack (p.w+1) p.cells+
      ((List.range' (stageChildStart n) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map price).sum := by
  intro price
  simp only [packedBandPrice,bandStagePrice,recursiveBandStageWork,p.stageCells,Nat.add_sub_cancel]
  ac_rfl

/-- All local stage costs have one coefficient independent of width and volume. -/
theorem recursiveBandStageWork_bound (r k : ℕ) (chart : ℝ) (setup : ℕ)
    (base swaps : StageRun → ℕ) (pack : ℝ) :
    ∃ C : ℝ, ∀ w V : ℕ, 0 < w → 0 < V →
      (recursiveBandStageWork r k chart setup base swaps pack w V : ℝ) ≤
        C*((V : ℝ)*(w : ℝ)^M8.Machine.BudgetBound.tau) := by
  choose coeff run using fun j => borrowedWorkerCost (base j) (swaps j) 0 0
  refine ⟨r+k*|LeafCore.C|+|pack|+setup+(stageRuns.map coeff).sum+|chart|+142081*26+3,?_⟩
  intro w V hw hv
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  let scale := (V : ℝ)*((w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau
  have vol : (V : ℝ) ≤ scale := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 w) M8.Machine.BudgetBound.exponent_range.1.le)
  have unit : 1 ≤ scale := (show (1 : ℝ) ≤ V by exact_mod_cast hv).trans vol
  have ceil (a : ℝ) : (⌈a*scale⌉₊ : ℝ) ≤ |a| *scale+1 := by
    apply (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self a) (zero_le_one.trans unit)))).trans
    exact (Nat.ceil_lt_add_one (mul_nonneg (abs_nonneg _) (zero_le_one.trans unit))).le
  have core := RevBudget.coreCost_le V (w+1) (L := ((w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)
    (by rw [max_eq_right (by omega : 1 ≤ w+1)])
  have cost : (LeafCore.coreCost V (w+1) : ℝ) ≤ |LeafCore.C| *scale := by
    simpa only [scale,mul_assoc] using core
  have runs (js : List StageRun) :
      ((js.map (fun j => (base j+swaps j*swapVolumeRate w)*V)).sum : ℝ) ≤ (js.map coeff).sum*scale := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add]
      rw [add_mul (coeff j)]
      exact add_le_add (by simpa only [Nat.zero_mul,Nat.add_zero] using run j w V hv) ih
  unfold recursiveBandStageWork
  rw [mul_assoc chart]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have cp := ceil pack
  have cc := ceil chart
  dsimp only [scale] at cp cc
  simp only [Nat.cast_add,Nat.cast_one] at cp cc
  dsimp only [scale] at *
  simp only [Nat.cast_add,Nat.cast_one] at *
  linarith only [mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg r : (0:ℝ) ≤ r),
    mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg setup : (0:ℝ) ≤ setup),cp,cc,runs stageRuns,vol,unit]

/-- The nine stage-local bills, remainder wrappers and bridges fit a single
parent-local coefficient. Recursive child prices are accounted for separately. -/
theorem recursiveBandParentLocalBound (linear core setup : Fin 9 → ℕ) (chart pack : Fin 9 → ℝ)
    (stageBase stageSwaps : Fin 9 → StageRun → ℕ) (init fixed base swaps : Fin 9 → ℕ) (bridge : ℕ) :
    let work := fun i => recursiveBandStageWork (linear i) (core i) (chart i) (setup i)
      (stageBase i) (stageSwaps i) (pack i)
    ∃ C : ℝ, ∀ p : CutoffNodeInput, (compiledParentLocal p work init fixed base swaps bridge : ℝ) ≤
      C*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau) :=
  compiledParentLocal_bound _ init fixed base swaps bridge
    (fun i => recursiveBandStageWork_bound (linear i) (core i) (chart i) (setup i)
      (stageBase i) (stageSwaps i) (pack i))

/-- The stage ranges and remainder entries partition one parent directory.
The parent coefficient may increase after its children have been compiled. -/
theorem recursiveBandParentTreeBound (linear core setup : Fin 9 → ℕ) (chart pack : Fin 9 → ℝ)
    (stageBase stageSwaps : Fin 9 → StageRun → ℕ) (init fixed base swaps : Fin 9 → ℕ)
    (bridge : ℕ) (leaf : Fin 9 → ℝ) (childRate D R : ℝ) (childRateBound : childRate ≤ R)
    (leafBound : ∀ i, leaf i ≤ R) :
    ∃ A : ℝ, ∀ p : CutoffNodeInput, p.cutoff < p.node.width →
      let fuel := p.depth-(p.path.length+1)
      let child i j := scheduledChild prime p.node (idleDirectoryIndex (i,j))
      let branch i j := if p.cutoff < (child i j).width then
        idleRecordOverhead p (fixed i) (base i) (swaps i)+cutoffTreeBudget D childRate p.cutoff fuel (child i j)
        else ⌊leaf i*((child i j).width : ℝ)^M8.Machine.BudgetBound.tau*volume prime (child i j)⌋₊
      (∑ i, packedBandPrice i D R (linear i) (core i) (chart i) (setup i)
        (stageBase i) (stageSwaps i) (pack i) p)+
        (∑ i, (init i*p.cells+(735*p.cells+(∑ j, branch i j)+1)+(142081*(10*p.cells+10)+1)))+
        bridge*p.cells+2 ≤ cutoffTreeBudget A R p.cutoff (p.depth-p.path.length) p.node := by
  obtain ⟨C,localBound⟩ := recursiveBandParentLocalBound linear core setup chart pack stageBase stageSwaps
    init fixed base swaps bridge
  refine ⟨max D C,?_⟩
  intro p active fuel child branch
  let budget j := cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node j)
  let time (i : ℕ) := if h : i < nodeChildren5.length then budget ⟨i,h⟩ else 0
  let fee i (w : ℕ) := if p.cutoff < w then idleRecordOverhead p (fixed i) (base i) (swaps i) else 0
  have each i j : branch i j ≤ fee i (child i j).width+budget (idleDirectoryIndex (i,j)) := by
    dsimp only [branch,fee,budget]
    split
    · exact Nat.add_le_add_left (cutoffTreeBudget_leaf_mono D childRateBound _ _ _) _
    · rename_i stopped
      have eq : cutoffTreeBudget D R p.cutoff fuel (child i j) =
          ⌊R*((child i j).width : ℝ)^M8.Machine.BudgetBound.tau*volume prime (child i j)⌋₊ := by
        cases fuel <;> simp [cutoffTreeBudget,stopped]
      change _ ≤ 0+cutoffTreeBudget D R p.cutoff fuel (child i j)
      rw [Nat.zero_add,eq]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (leafBound i) (by positivity)) (by positivity))
  have window i := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j)
  simp only [Finset.sum_add_distrib] at window
  let localFee i := init i*p.cells+735*p.cells+1+(142081*(10*p.cells+10)+1)+
    160*((remainderRanks i).map (fun r => fee i (r*(p.w+1)))).sum
  have combined := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (show init i*p.cells+(735*p.cells+(∑ j, branch i j)+1)+(142081*(10*p.cells+10)+1) ≤
      localFee i+∑ j, budget (idleDirectoryIndex (i,j)) by
      have h := window i
      change _ ≤ (∑ j, fee i (scheduledChild prime p.node (idleDirectoryIndex (i,j))).width)+_ at h
      rw [idleWindowWidthSum] at h
      dsimp only [localFee]
      omega))
  have partition := nodeChildDirectoryBill time
  have lookup (j : Fin nodeChildren5.length) : time j.val = budget j := dite_eq_left j.isLt
  simp only [lookup] at partition
  have localBill := Nat.le_floor ((localBound p).trans
    (mul_le_mul_of_nonneg_right (le_max_right D C) (by positivity)))
  dsimp only [compiledParentLocal] at localBill
  have children := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    treeLocal_mono (le_max_left D C) R p.cutoff fuel (scheduledChild prime p.node j))
  rw [p.remainingDepth_eq active,cutoffTreeBudget,ite_eq_left active]
  simp only [packedBandPrice_eq,Finset.sum_add_distrib]
  dsimp only [localFee,fee] at combined
  simp only [Finset.sum_add_distrib] at combined localBill
  dsimp only [time,budget,fuel] at *
  omega

/-- The nine packed stages and their bridges compose with the nine remainder windows.
Each stage retains its own chart costs and the shared rate for recursive children. -/
theorem recursiveBandParent {U Config : Type} :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (bridgeRate : ℕ) (linear core setup : Fin 9 → ℕ) (chart pack : Fin 9 → ℝ)
      (base swaps : Fin 9 → StageRun → ℕ),
    ∀ (input : Config → CutoffNodeInput) (blocks : Config → ℕ),
      (∀ c, (input c).root.Positive) → (∀ c, 142080^((input c).depth+1) ∣ (input c).root.rows) →
      (∀ c, (input c).root.beforeH = blocks c*prime^(64*(input c).root.width)) →
      (∀ c, 49*((input c).w+1) ≤ 64*(input c).cutoff) → ∀ R, leaf ≤ R →
    let w := fun c => (input c).w+1
    let W := fun c => (input c).idleWidth*142080
    let V := fun c => (input c).cells
    let stageCost := fun c n => packedBandPrice n D R (linear n) (core n) (chart n) (setup n) (base n) (swaps n) (pack n) (input c)
    ∀ idleCost : Config → Fin 9 → ℕ,
    (∀ n : Fin 9, ∃ (P : Type) (T : ℕ) (body : P → Pr P T Q prime U), ∃ code src dst, ∃ seed : Config → Stacks T prime,
      LoadsPackedSeed (nodeSeedWords ∘ input) (CutoffNodeInput.cells ∘ input) seed ∧
      ∀ c, PackedPieceHandoffWithReserve cleanupWeight (fun l r => ∑ j, cleanupWeight (l j) (r j)) (V c)
        (fun x y => ∀ j : Fin (W c), let addr := fun z => flatWindowEquiv (w c) (W c) (windowState (w c) z,j)
          readRoles addr y = (Piece.remainder n.val).run (readRoles addr x)) body code src dst (seed c) (idleCost c n)) →
    ∃ (P : Type) (T : ℕ) (body : P → Pr P T Q prime U), ∃ code src dst, ∃ seed : Config → Stacks T prime,
      LoadsPackedSeed (nodeSeedWords ∘ input) (CutoffNodeInput.cells ∘ input) seed ∧
      ∀ c, PackedPieceHandoffWithReserve cleanupWeight (fun l r => ∑ j, cleanupWeight (l j) (r j)) (V c)
        (packedChildOutput (w c) (V c)) body code src dst (seed c)
        ((∑ i, stageCost c i)+(∑ i, idleCost c i)+bridgeRate*V c+2) := by
  classical
  choose qs stages using fun n => packedBandStage (U := U) n
  obtain ⟨q,build⟩ := assembledFlatNodeWithCounters (U := U) (Config := Config)
  refine ⟨max (Finset.univ.sup qs) q,?_⟩
  intro Q fits
  choose minimum leaf compile using fun n => stages n
    ((Finset.le_sup (Finset.mem_univ n)).trans ((le_max_left ..).trans fits))
  obtain ⟨M,bound⟩ := Finite.exists_le minimum
  obtain ⟨L,leafBound⟩ := Finite.exists_le leaf
  refine ⟨M,L,?_⟩
  intro D enough
  obtain ⟨bridgeRate,assemble⟩ := build ((le_max_right ..).trans fits)
  choose T src dst Label host code linear core chart setup base swaps pack seed loader run using
    fun n => compile n D ((bound n).trans enough)
  refine ⟨bridgeRate,linear,core,setup,chart,pack,base,swaps,?_⟩
  intro input blocks root rows label band R large w W V stageCost idleCost windows
  have pos (c) : 0 < V c := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos (input c).idlePositive (by decide))
  have parent := assemble (LoadsPackedSeed (nodeSeedWords ∘ input) V)
    (LoadsPackedSeed.fixed _ _ pos) (fun _ _ left right => left.join right)
    w W V (fun _ => rfl) pos (fun _ => Equiv.refl _) stageCost idleCost
  simp only [Equiv.refl_apply] at parent
  apply parent
  · intro n
    exact ⟨Label n,T n,host n,code n,src n,dst n,seed n ∘ input,loadAtInput input (loader n),fun c => stageInParent n (input c).stageTail
      (input c).sweepVolume (run n (input c) (blocks c) (root c) (rows c) (label c) (band c) R ((leafBound n).trans large))⟩
  · exact windows

/-- Execute all nine remainder windows from one recursive record family. -/
theorem recursiveBandParentWithRecords {U Config : Type} :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∀ {P : Type} {N : ℕ} {body : P → Pr P N Q prime U} {dst : Fin (142081+2) ↪ Fin N} {leafRate : ℝ}
      {Child : Type} {childInput : Child → CutoffNodeInput} {permits : Child → ℕ → ℕ → Prop},
    RecordTreeFamily childInput body dst leafRate permits →
    ∃ minimum stageLeaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (bridgeRate : ℕ) (linear core setup : Fin 9 → ℕ) (chart pack : Fin 9 → ℝ)
      (stageBase stageSwaps : Fin 9 → StageRun → ℕ) (init fixed base swaps : Fin 9 → ℕ) (leaf : Fin 9 → ℝ),
    ∀ (input : Config → CutoffNodeInput) (blocks : Config → ℕ),
      (∀ c, 49*((input c).w+1) ≤ 64*(input c).cutoff) →
      (∀ c, (input c).root.Positive) → (∀ c, 142080^((input c).depth+1) ∣ (input c).root.rows) →
      (∀ c, (input c).root.beforeH = blocks c*prime^(64*(input c).root.width)) →
      let child c i j := scheduledChild prime (input c).node (idleDirectoryIndex (i,j))
      (∀ c i j, (input c).cutoff < (child c i j).width →
        ChildRecordAt childInput permits D leafRate (input c) (idleDirectoryIndex (i,j))) →
      let branch c i j := let p := input c; if p.cutoff < (child c i j).width then
        idleRecordOverhead p (fixed i) (base i) (swaps i)+cutoffTreeBudget D leafRate p.cutoff
          (p.depth-(p.path.length+1)) (child c i j)
        else ⌊leaf i*((child c i j).width : ℝ)^M8.Machine.BudgetBound.tau*volume prime (child c i j)⌋₊
      let idleCost c i := let V := (input c).cells
                          init i*V+(735*V+(∑ j, branch c i j)+1)+(142081*(10*V+10)+1)
      ∀ R : ℝ, stageLeaf ≤ R →
      ∃ (A : Type) (T : ℕ) (host : A → Pr A T Q prime U), ∃ code src dst, ∃ seed : Config → Stacks T prime,
      LoadsPackedSeed (nodeSeedWords ∘ input) (CutoffNodeInput.cells ∘ input) seed ∧
        ∀ c, let p := input c
        PackedPieceHandoffWithReserve cleanupWeight (fun l r => ∑ j, cleanupWeight (l j) (r j)) p.cells
          (packedChildOutput (p.w+1) p.cells) host code src dst (seed c)
          ((∑ i, packedBandPrice i D R (linear i) (core i) (chart i) (setup i) (stageBase i) (stageSwaps i) (pack i) p)+
            (∑ i, idleCost c i)+bridgeRate*p.cells+2) := by
  classical
  obtain ⟨q,parent⟩ := recursiveBandParent (U := U) (Config := Config)
  let merge := 7+(CyclicRowCycle.states 142080+5)+4
  let header := (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)
  let swap := (@rowSwapBlock BinaryRadixEqualShared.supplierNet).states
  refine ⟨max q (max columnCapacity (max swap (max (merge+merge) header))),?_⟩
  intro Q fits P N body dst leafRate Child childInput permits family
  obtain ⟨stageMinimum,stageLeaf,build⟩ := parent ((Nat.le_max_left ..).trans fits)
  have room := (Nat.le_max_right ..).trans fits
  have workerRoom := (Nat.le_max_right ..).trans room
  have aux := (Nat.le_max_right ..).trans workerRoom
  choose T table program src out seed init fixed base swaps minimum leaf loader nonneg positive run using
    fun i => seededIdleWindowWithReserve family ((Nat.le_max_left ..).trans room) ((Nat.le_max_left ..).trans workerRoom)
      ((Nat.le_max_left ..).trans aux) ((Nat.le_max_right ..).trans aux) i (fun l r => ∑ j, cleanupWeight (l j) (r j))
  obtain ⟨M,bound⟩ := Finite.exists_le minimum
  refine ⟨max M stageMinimum,stageLeaf,?_⟩
  intro D enough
  obtain ⟨bridgeRate,linear,core,setup,chart,pack,stageBase,stageSwaps,assemble⟩ := build D ((le_max_right ..).trans enough)
  refine ⟨bridgeRate,linear,core,setup,chart,pack,stageBase,stageSwaps,init,fixed,base,swaps,leaf,?_⟩
  intro input blocks band root rows label child children branch idleCost R large
  apply assemble input blocks root rows label band R large idleCost
  intro i
  exact ⟨_,T i,table i,program i,src i,out i,seed i ∘ input,loadAtInput input (loader i),fun c =>
    run i D ((bound i).trans ((le_max_left ..).trans enough)) (input c) (blocks c) (root c) (rows c) (label c) (children c i)⟩

/-- An installed child family suffices to run the packed parent at a single tree price. -/
theorem budgetedRecursiveBandParent {U Config : Type} :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∀ {P : Type} {N : ℕ} {body : P → Pr P N Q prime U} {dst : Fin (142081+2) ↪ Fin N} {leafRate : ℝ}
      {Child : Type} {childInput : Child → CutoffNodeInput} {permits : Child → ℕ → ℕ → Prop},
    RecordTreeFamily childInput body dst leafRate permits →
    ∃ D A R : ℝ,
    ∀ (input : Config → CutoffNodeInput) (blocks : Config → ℕ),
      (∀ c, 49*((input c).w+1) ≤ 64*(input c).cutoff) →
      (∀ c, (input c).root.Positive) → (∀ c, 142080^((input c).depth+1) ∣ (input c).root.rows) →
      (∀ c, (input c).root.beforeH = blocks c*prime^(64*(input c).root.width)) →
      let child c i j := scheduledChild prime (input c).node (idleDirectoryIndex (i,j))
      (∀ c i j, (input c).cutoff < (child c i j).width →
        ChildRecordAt childInput permits D leafRate (input c) (idleDirectoryIndex (i,j))) →
      (∀ c, (input c).cutoff < (input c).node.width) →
      ∃ (P : Type) (T : ℕ) (body : P → Pr P T Q prime U), ∃ code src dst, ∃ seed : Config → Stacks T prime,
        LoadsPackedSeed (nodeSeedWords ∘ input) (CutoffNodeInput.cells ∘ input) seed ∧
        ∀ c, let p := input c
        PackedPieceHandoffWithReserve cleanupWeight (fun l r => ∑ j, cleanupWeight (l j) (r j)) p.cells
          (packedChildOutput (p.w+1) p.cells) body code src dst (seed c)
          (cutoffTreeBudget A R p.cutoff (p.depth-p.path.length) p.node) := by
  obtain ⟨q,build⟩ := recursiveBandParentWithRecords (U := U) (Config := Config)
  refine ⟨q,?_⟩
  intro Q fits P N body dst leafRate Child childInput permits family
  obtain ⟨D,stageLeaf,compile⟩ := build fits family
  obtain ⟨bridge,linear,core,setup,chart,pack,stageBase,stageSwaps,init,fixed,base,swaps,leaf,run⟩ :=
    compile D le_rfl
  obtain ⟨L,bound⟩ := Finite.exists_le leaf
  let R := max stageLeaf (max leafRate L)
  obtain ⟨A,price⟩ := recursiveBandParentTreeBound linear core setup chart pack stageBase stageSwaps
    init fixed base swaps bridge leaf leafRate D R ((le_max_left ..).trans (le_max_right ..))
    (fun i => (bound i).trans ((le_max_right ..).trans (le_max_right ..)))
  refine ⟨D,A,R,?_⟩
  intro input blocks band root rows label child records active
  obtain ⟨P,T,host,code,src,dst,seed,load,execute⟩ :=
    run input blocks band root rows label records R (le_max_left ..)
  refine ⟨P,T,host,code,src,dst,seed,load,?_⟩
  intro c p x u S words fresh
  obtain ⟨z,F,m,y,exec,bill,user,out,act⟩ := execute c x u S words fresh
  refine ⟨z,F,m,y,exec,?_,user,out,act⟩
  intro js nd
  exact (bill js nd).trans (Nat.add_le_add_left (Nat.add_le_add_right (price p (active c)) _) _)

end IntegerMultBounds.MathlibTM2.M6.BitNode
