module

public import IntegerMultBounds.MathlibTM2.M6.BitCorrectedWideStage
public import IntegerMultBounds.MathlibTM2.M6.BitCompactFlatChart

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance flatWideStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Run the installed stage in the flat coordinates of the parent remainder. -/
theorem flatWideStage {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (installed : WideStageOn blocks stage registers directory counters split temp buffer D R dst host) :
    ∃ states space enterSpace leaveSpace : ℕ, states ≤ Q →
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ (Z : ℕ) (fan : Fin (142081+2) ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin (T+N) ↪ Fin Z)
      (F : Type) (body : F → Pr F ((Z+273)+LeafCore.small) Q prime U) (work : CutoffNodeInput → ℕ),
    let pad := Fin.castAddEmb LeafCore.small (n := Z+273)
    let place := (Fin.castAddEmb 273 (n := Z)).trans pad
    let full := fan.trans place
    (∃ C : ℝ, ∀ p, (work p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
    (∀ i j, fan i ≠ parent j) ∧ (∀ i j, fan i ≠ external j) ∧ (∀ i j, external i ≠ parent j) ∧
    ∀ {A K : ℕ} (mid : Fin ((Z+273)+LeafCore.small) ↪ Fin A)
      (entry ret : Fin (rowSwapBlock.tapes+35) ↪ Fin A) (chart : Fin 6 ↪ Fin A),
    space ≤ K → (∀ i j, entry i ≠ mid j) → (∀ i j, ret i ≠ mid j) → (∀ i j, chart i ≠ mid j) →
    (∀ i j, entry i ≠ chart j) → (∀ i j, ret i ≠ chart j) → (∀ i j, ret i ≠ entry j) →
    let outer := mid.trans (Fin.castAddEmb (24+K))
    let table := fun f => embProg outer id (body f)
    let inner := full.trans outer
    ∀ {H : ℕ} (embed : Fin (A+(24+K)) ↪ Fin H)
      (load : Fin (rowSwapBlock.tapes+35+enterSpace) ↪ Fin H) (unload : Fin leaveSpace ↪ Fin H)
      (flat : Fin 6 ↪ Fin H), (∀ i j, load i ≠ embed j) → (∀ i j, unload i ≠ embed j) →
      (∀ i j, unload i ≠ load j) → (∀ i j, flat i ≠ embed j) →
      (∀ i j, load i ≠ flat j) → (∀ i j, unload i ≠ flat j) →
    let live := inner.trans embed
    let machine := fun f => embProg embed id (table f)
    ∃ (code : Pr F H Q prime U) (rate coreRate : ℕ) (enterRate leaveRate : ℝ),
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun phase j => stagePhaseChild stage phase (invocationPart j)
      p.cutoff < p.w+1 →
      (∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p (child phase j i)) →
      let V := (prime^(p.w+1))^16*p.stageWidth
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let price := work p+
        ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum
      ∀ (initial : Stacks ((Z+273)+LeafCore.small) prime),
        (∀ i j, initial.R (pad (borrowedHeaders Z i j)) = (Routines.hdr
          (helperAdjacentView (p.w+1) 1 (p.B*prime^(64*((p.w+1)*64))*p.stageFactor) i) j).map bitSymbol) →
        (∀ j : Fin LeafCore.small, initial.L (j.natAdd (Z+273)) = [] ∧ initial.R (j.natAdd (Z+273)) = []) →
        StagePhaseControls p r fields cut count (caller temp) (caller buffer) parent external (embStk place initial) →
        initial.L (place (external 4)) = [] →
        (∀ j, (∀ i, fan i ≠ j) → (∀ i, parent i ≠ j) → (∀ i, external i ≠ j) →
          initial.L (place j) = [] ∧ initial.R (place j) = []) →
        ∀ (seed : Stacks (A+(24+K)) prime),
        (∀ j, (∀ i, full i ≠ j) → seed.L (outer j) = initial.L j ∧ seed.R (outer j) = initial.R j) →
        (∀ i : Fin 4, seed.R ((chart (i.castAdd 2)).castAdd _) = stageChartWords (p.w+1) (p.idleWidth*142080) true i) →
        seed.R ((chart 4).castAdd _) = [] → seed.R ((chart 5).castAdd _) = [] →
        (∀ i, i.val ≠ 24 → seed.L ((entry i).castAdd _) = [] ∧ seed.R ((entry i).castAdd _) = []) →
        (∀ i, i.val ≠ 24 → seed.L ((ret i).castAdd _) = [] ∧ seed.R ((ret i).castAdd _) = []) →
        (∀ j : Fin (24+K), seed.L (j.natAdd A) = [] ∧ seed.R (j.natAdd A) = []) →
        ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan live x S →
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        (∀ j, (∀ i, inner i ≠ j) → S.L (embed j) = seed.L j ∧ S.R (embed j) = seed.R j) →
        (∀ i : Fin 4, S.R (flat (i.castAdd 2)) = stageChartWords (p.w+1) (p.idleWidth*142080) false i) →
        S.L (flat 4) = [] → S.R (flat 4) = [] → S.R (flat 5) = [] →
        (∀ i, S.L (load i) = [] ∧ S.R (load i) = []) → (∀ i, S.L (unload i) = [] ∧ S.R (unload i) = []) →
        ∃ z G t y, Exec machine code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (⌈enterRate*V*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+
            (rate*V+coreRate*LeafCore.coreCost V (p.w+1)+price)+
            ⌈leaveRate*V*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+2*(142081*(2*V+4+14*V+19)+1)) ∧
          HelperFan live y G ∧
          (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (G.L j) (G.R j) ≤ 2*V+4) ∧
          (∀ l, (∀ i, embed i ≠ l) → (∀ i, load i ≠ l) → G.L l = S.L l ∧ G.R l = S.R l) ∧
          ∀ j : Fin (p.idleWidth*142080),
            let address := fun v => (flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)).cast p.stageCells.symm
            readRoles address y = (Piece.stage stage).run (readRoles address x) := by
  obtain ⟨q,space,correct⟩ := correctedWideStage blocks stage registers directory counters split temp buffer D R dst host installed
  obtain ⟨a,b,s,charts⟩ := compactFlatChartWorker stage
  refine ⟨max q s,space,a,b,?_⟩
  intro cap caller regs fields count bank r cut
  obtain ⟨Z,fan,external,parent,F,body,work,bound,fp,fe,ep,run⟩ := correct ((le_max_left ..).trans cap)
  refine ⟨Z,fan,external,parent,F,body,work,?_⟩
  intro pad place full
  refine ⟨bound,fp,fe,ep,?_⟩
  intro A K mid entry ret chart room ea ra ca ec rc re outer table inner H embed load unload flat la ua ul fa lf uf live machine
  obtain ⟨worker,rate,coreRate,stageRun⟩ := run mid entry ret chart room ea ra ca ec rc re
  obtain ⟨enterRate,leaveRate,code,applyChart⟩ := charts table worker embed inner load unload flat
    ((le_max_right ..).trans cap) la ua ul fa lf uf
  refine ⟨code,rate,coreRate,enterRate,leaveRate,?_⟩
  intro p pos rows align off child wide recurse V time price initial archived scratch ctrl hl vacant seed
    seedStock innerWords ht hs eFree rFree auxFree x u S rep weight same flatWords flatL flatR flatB startFree finishFree
  apply applyChart p.w (p.idleWidth*142080) (Nat.mul_pos p.idlePositive (by decide)) p.stageCells.symm
    (rate*V+coreRate*LeafCore.coreCost V (p.w+1)+price) seed _ x u S rep weight same
    (flatWords 0) (flatWords 1) (flatWords 2) (flatWords 3) flatL flatR flatB startFree finishFree
  intro data v L ready compact frame
  let ext := Fin.castAddEmb (24+K) (n := A)
  have other l (away : ∀ i, l ≠ mid i) := frame (ext l) (fun i => ext.injective.ne (away _).symm)
  have words i := other (chart i) (ca i)
  obtain ⟨z,G,t,y,exec,user,bill,out,bounded,_,_,action⟩ :=
    stageRun p pos rows align off wide recurse initial archived scratch ctrl hl vacant data v L ready compact
      (fun j outside => by
        have h := frame (outer j) (fun i => outer.injective.ne (outside i))
        exact ⟨h.1.trans (seedStock j outside).1,h.2.trans (seedStock j outside).2⟩)
      (fun i => (words _).2.trans (innerWords i)) ((words 4).2.trans ht) ((words 5).2.trans hs)
      (fun i ne => ⟨(other _ (ea i)).1.trans (eFree i ne).1,(other _ (ea i)).2.trans (eFree i ne).2⟩)
      (fun i ne => ⟨(other _ (ra i)).1.trans (rFree i ne).1,(other _ (ra i)).2.trans (rFree i ne).2⟩)
      (fun j => by
        have h := frame (j.natAdd A) (fun i eq => by
          have v := congrArg Fin.val eq
          change (mid (full i)).val = A+j.val at v
          omega)
        exact ⟨h.1.trans (auxFree j).1,h.2.trans (auxFree j).2⟩)
  refine ⟨z,G,t,y,exec,bill,user,out,bounded,?_⟩
  have lift := correctedSweepRead stage p.sweepVolume data y action
  have transport (W : ℕ) (width : p.B*prime^(64*((p.w+1)*64))*p.stageFactor = W)
      (size : (prime^(p.w+1))^128*W = (prime^(p.w+1))^16*p.stageWidth) :
      ∀ j, sweepRoles stage 0 j (sweepView size y) =
        (Piece.stage stage).run (sweepRoles stage 0 j (sweepView size data)) := by
    subst W
    exact lift
  exact transport _ p.stageTail p.stageCells.symm

end IntegerMultBounds.MathlibTM2.M6.BitNode
