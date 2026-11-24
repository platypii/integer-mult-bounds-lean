module

public import IntegerMultBounds.MathlibTM2.M6.BitBandPackedStage
public import IntegerMultBounds.MathlibTM2.M6.BitCompactBandParent
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Certificates.PR589 RecursiveInterchangeLayout
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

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

end IntegerMultBounds.MathlibTM2.M6.BitNode
