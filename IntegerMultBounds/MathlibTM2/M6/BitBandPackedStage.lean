module

public import IntegerMultBounds.MathlibTM2.M6.BitBandFlatStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

open SweepFile in
/-- A complete compact stage from packed input to packed output in the first recursive band. -/
theorem packedBandExecution {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (T : ℕ) (src dst : Fin (142081+2) ↪ Fin T) (Label : Type) (host : Label → Pr Label T Q prime U)
      (code : Pr Label T Q prime U) (r coreRate : ℕ) (C : ℝ) (setupRate : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ) (initial : CutoffNodeInput → Stacks T prime),
      LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells initial ∧ ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      let seed := initial c
      let w := c.w+1
      let V := (prime^w)^16*c.stageWidth
      let W := c.B*prime^(64*(w*64))*c.stageFactor
      let price := r*c.cells+coreRate*LeafCore.coreCost c.cells w+
        bandStagePrice n D R pack setupRate base swaps c
      ∀ x u S, ParentStageWords (fun i => src (i.castAdd 2)) src V x S →
        (∀ j, (∀ i, src i ≠ j) → S.L j = seed.L j ∧ S.R j = seed.R j) →
        ∃ z F k y, Exec host code (mk u S) k (mk z F) ∧
          (∀ js : List _, js.Nodup → k+counterCharge dst F+tapeCharge cleanupWeight js F ≤
            tapeCharge cleanupWeight js S+(price+⌈C*V*(w : ℝ)^M8.Machine.BudgetBound.tau⌉₊)+
              (142081*(12*V+14)+1)+counterCharge src S) ∧ z.user = u.user ∧
          ParentStageWords (fun i => dst (i.castAdd 2)) dst V y F ∧ ∀ j : Fin W,
            let address := fun v => (flatWindowEquiv w W (windowState w v,j)).cast c.sweepVolume
            readRoles address y = (Piece.stage n).run (readRoles address x) := by
  obtain ⟨q,build⟩ := recordFlatBandStage (U := U) n
  refine ⟨q,?_⟩
  intro Q fits
  obtain ⟨minimum,leaf,compile⟩ := build fits
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨t,H,fan,mid,src,P,host,worker,inner,r,k,C,setupRate,base,swaps,pack,install,apart,run⟩ := compile D large
  obtain ⟨seed,load,read⟩ := loadSweepWorkerSeed fan mid src apart install
  let live := fan.trans mid
  obtain ⟨code,wrap⟩ := flatWordStageWithCounterReserve live host worker
  let place := Exit.chart 0 H
  refine ⟨_,live.trans place,returnedFan live,P,fun f => embProg place id (host f),code,r,k,C,setupRate,base,swaps,pack,
    fun c => flatStageSeed (seed c),load.flatStage,?_⟩
  intro c blocks root rows label band R enough initial w V W price
  apply wrap (seed c)
  intro x u S words fresh
  obtain ⟨stock,headers,clear⟩ := read c S fresh
  obtain ⟨z,F,m,y,exec,user,out,act,bill⟩ := run c blocks root rows label band R enough x u S words.helperFan stock headers clear
  refine ⟨z,F,m,y,exec,?_,user,out,act⟩
  intro js nd
  have h := bill js nd
  change (m : ℝ)+tapeCharge cleanupWeight (frameSlots live) F+tapeCharge cleanupWeight js F ≤
    tapeCharge cleanupWeight js S+price+C*c.cells*(w : ℝ)^M8.Machine.BudgetBound.tau+
      tapeCharge cleanupWeight (frameSlots live) S at h
  have hv : V = c.cells := c.stageCells
  rw [← hv] at h
  have rounded := Nat.le_ceil (C*V*(w : ℝ)^M8.Machine.BudgetBound.tau)
  exact_mod_cast (by linarith only [h,rounded] :
    (m : ℝ)+tapeCharge cleanupWeight (frameSlots live) F+tapeCharge cleanupWeight js F ≤
      tapeCharge cleanupWeight js S+(price+(⌈C*V*(w : ℝ)^M8.Machine.BudgetBound.tau⌉₊ : ℝ))+
        tapeCharge cleanupWeight (frameSlots live) S)

noncomputable def packedBandPrice (n : Fin 9) (D R : ℝ) (r k : ℕ) (C : ℝ)
    (setup : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ) (c : CutoffNodeInput) : ℕ :=
  r*c.cells+k*LeafCore.coreCost c.cells (c.w+1)+bandStagePrice n D R pack setup base swaps c+
    ⌈C*c.cells*((c.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+(142081*(12*c.cells+14)+1)

/-- The flat parent can use each stage directly at its packed tape ports. -/
theorem packedBandStage {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (T : ℕ) (src dst : Fin (142081+2) ↪ Fin T) (Label : Type) (host : Label → Pr Label T Q prime U)
      (code : Pr Label T Q prime U) (r coreRate : ℕ) (C : ℝ) (setupRate : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ) (initial : CutoffNodeInput → Stacks T prime),
      LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells initial ∧ ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      let w := c.w+1
      let V := (prime^w)^16*c.stageWidth
      let W := c.B*prime^(64*(w*64))*c.stageFactor
      PackedPieceHandoffWithReserve cleanupWeight (fun l r => ∑ j, cleanupWeight (l j) (r j)) V
        (fun x y => ∀ j : Fin W,
          let address := fun v => (flatWindowEquiv w W (windowState w v,j)).cast c.sweepVolume
          readRoles address y = (Piece.stage n).run (readRoles address x)) host code src dst (initial c)
        (packedBandPrice n D R r coreRate C setupRate base swaps pack c) := by
  obtain ⟨states,build⟩ := packedBandExecution (U := U) n
  refine ⟨states,?_⟩
  intro Q fits
  obtain ⟨minimum,leaf,compile⟩ := build fits
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨T,src,dst,P,body,code,r,k,C,setup,base,swaps,pack,seed,load,run⟩ := compile D large
  refine ⟨T,src,dst,P,body,code,r,k,C,setup,base,swaps,pack,seed,load,?_⟩
  intro c blocks root rows label band R enough w V W x u S words fresh
  obtain ⟨z,F,t,y,exec,paid,user,out,action⟩ := run c blocks root rows label band R enough x u S words fresh
  refine ⟨z,F,t,y,exec,?_,user,out,action⟩
  intro js nd
  have h := paid js nd
  simpa only [packedBandPrice,V,w,c.stageCells,counterCharge,Nat.add_assoc] using h

end IntegerMultBounds.MathlibTM2.M6.BitNode
