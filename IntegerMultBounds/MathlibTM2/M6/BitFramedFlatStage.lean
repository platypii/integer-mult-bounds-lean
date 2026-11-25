module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedCorrectedStage
public import IntegerMultBounds.MathlibTM2.M6.BitFlatWideStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedFlatStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Execute the framed stage in the flat remainder coordinates. -/
theorem framedFlatStage :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9),
    ∃ space enterSpace leaveSpace : ℕ, flatWideStates stage ≤ Q →
    ∃ (Z : ℕ) (fan : Fin (142081+2) ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin rowT ↪ Fin Z)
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
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entryCode base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let price := work p+
        ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum
      ∀ (x : Fin 142081 → Fin V → ZMod 2) (u : HS H Q prime U) (S : Stacks H prime),
        let seed := embStk embed S
        let initial := embStk outer seed
        let base := place.trans (outer.trans embed)
        WideStageHeaders p (fun i j => embed (outer (pad (borrowedHeaders Z i j)))) flat
          (chart.trans ((Fin.castAddEmb (24+K)).trans embed)) (external.trans base) (parent.trans base)
          r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer S →
        (∀ j : Fin LeafCore.small, initial.L (j.natAdd (Z+273)) = [] ∧ initial.R (j.natAdd (Z+273)) = []) →
        initial.L (place (external 4)) = [] →
        (∀ j, (∀ i, fan i ≠ j) → (∀ i, parent i ≠ j) → (∀ i, external i ≠ j) →
          initial.L (place j) = [] ∧ initial.R (place j) = []) →
        seed.R ((chart 4).castAdd _) = [] → seed.R ((chart 5).castAdd _) = [] →
        (∀ i, i.val ≠ 24 → seed.L ((entry i).castAdd _) = [] ∧ seed.R ((entry i).castAdd _) = []) →
        (∀ i, i.val ≠ 24 → seed.L ((ret i).castAdd _) = [] ∧ seed.R ((ret i).castAdd _) = []) →
        (∀ j : Fin (24+K), seed.L (j.natAdd A) = [] ∧ seed.R (j.natAdd A) = []) →
        HelperFan live x S →
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        S.L (flat 4) = [] → S.R (flat 4) = [] → S.R (flat 5) = [] →
        (∀ i, S.L (load i) = [] ∧ S.R (load i) = []) → (∀ i, S.L (unload i) = [] ∧ S.R (unload i) = []) →
        ∃ z G t y, Exec machine code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (⌈enterRate*V*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+
            (rate*V+coreRate*LeafCore.coreCost V (p.w+1)+price)+
            ⌈leaveRate*V*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+2*(142081*(2*V+4+14*V+19)+1)) ∧
          HelperFan live y G ∧
          (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (G.L j) (G.R j) ≤ 2*V+4) ∧
          (∀ j, let l := embed (outer (place (parent j))); G.L l = S.L l ∧ G.R l = S.R l) ∧
          (∀ l, (∀ i, embed i ≠ l) → (∀ i, load i ≠ l) → G.L l = S.L l ∧ G.R l = S.R l) ∧
          ∀ j : Fin (p.idleWidth*142080),
            let address := fun v => flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)
            readRoles address y = (Piece.stage stage).run (readRoles address x) := by
  obtain ⟨need,build⟩ := framedCorrectedStage
  refine ⟨need,?_⟩
  intro P U T Q enough host base out apart ports baseOff outOff entryCode framed chain stage
  obtain ⟨space,correct⟩ := build enough host base out apart ports baseOff outOff entryCode framed chain stage
  let chart := compactFlatChartWorker stage
  let a := chart.choose
  let b := chart.choose_spec.choose
  refine ⟨space,a,b,?_⟩
  intro cap
  obtain ⟨Z,fan,external,parent,F,body,work,bound,fp,fe,ep,run⟩ := correct ((le_max_left ..).trans cap)
  refine ⟨Z,fan,external,parent,F,body,work,?_⟩
  intro pad place full
  refine ⟨bound,fp,fe,ep,?_⟩
  intro A K mid entry ret chart room ea ra ca ec rc re outer table inner H embed load unload flat la ua ul fa lf uf live machine
  obtain ⟨worker,rate,coreRate,stageRun⟩ := run mid entry ret chart room ea ra ca ec rc re
  obtain ⟨enterRate,leaveRate,code,applyChart⟩ := (compactFlatChartWorker stage).choose_spec.choose_spec.choose_spec table worker embed inner load unload flat
    ((le_max_right ..).trans cap) la ua ul fa lf uf
  refine ⟨code,rate,coreRate,enterRate,leaveRate,?_⟩
  intro p blocks pos rows align wide D R smaller r V time price x u S seed initial base headers scratch hl vacant
    ht hs eFree rFree auxFree rep weight flatL flatR flatB startFree finishFree
  obtain ⟨archived,flatWords,innerWords,phase⟩ := headers
  have ctrl : StagePhaseControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent external (embStk place initial) :=
    ⟨phase.controls,phase.modulus,phase.spectator,phase.unit,phase.atom,phase.temp,phase.saved,phase.cutoff⟩
  apply applyChart p.w (p.idleWidth*142080) (Nat.mul_pos p.idlePositive (by decide)) p.stageCells.symm
    (rate*V+coreRate*LeafCore.coreCost V (p.w+1)+price) seed (fun j => outer (place (parent j)))
    (fun i j => outer.injective.ne (place.injective.ne (fp i j))) _ x u S rep weight (fun _ _ => ⟨rfl,rfl⟩)
    (flatWords 0) (flatWords 1) (flatWords 2) (flatWords 3) flatL flatR flatB startFree finishFree
  intro data v L ready compact frame
  let ext := Fin.castAddEmb (24+K) (n := A)
  have other l (away : ∀ i, l ≠ mid i) := frame (ext l) (fun i => ext.injective.ne (away _).symm)
  have words i := other (chart i) (ca i)
  obtain ⟨z,G,t,y,exec,user,bill,out,bounded,_,kept,action⟩ :=
    stageRun p blocks pos rows align wide D R smaller initial (by simpa only [p.stageTail,initial,seed,embStk,Function.comp_apply,pad] using archived) scratch ctrl hl vacant data v L ready compact
      (fun j outside => frame (outer j) (fun i => outer.injective.ne (outside i)))
      (fun i => (words _).2.trans (innerWords i)) ((words 4).2.trans ht) ((words 5).2.trans hs)
      (fun i ne => ⟨(other _ (ea i)).1.trans (eFree i ne).1,(other _ (ea i)).2.trans (eFree i ne).2⟩)
      (fun i ne => ⟨(other _ (ra i)).1.trans (rFree i ne).1,(other _ (ra i)).2.trans (rFree i ne).2⟩)
      (fun j => by
        have h := frame (j.natAdd A) (fun i eq => by
          have v := congrArg Fin.val eq
          change (mid (full i)).val = A+j.val at v
          omega)
        exact ⟨h.1.trans (auxFree j).1,h.2.trans (auxFree j).2⟩)
  refine ⟨z,G,t,y,exec,by simpa only [V,p.stageCells] using bill,user,out,bounded,fun j => kept (mid (place (parent j)))
    (fun i => mid.injective.ne (place.injective.ne (fp i j))) (fun i => ea i _) (fun i => ra i _),?_⟩
  have lift := correctedSweepRead stage p.sweepVolume data y action
  have transport (W : ℕ) (width : p.B*prime^(64*((p.w+1)*64))*p.stageFactor = W)
      (size : (prime^(p.w+1))^128*W = (prime^(p.w+1))^16*p.stageWidth) :
      ∀ j, sweepRoles stage 0 j (sweepView size y) =
        (Piece.stage stage).run (sweepRoles stage 0 j (sweepView size data)) := by
    subst W
    exact lift
  exact transport _ p.stageTail p.stageCells.symm

end IntegerMultBounds.MathlibTM2.M6.BitNode
