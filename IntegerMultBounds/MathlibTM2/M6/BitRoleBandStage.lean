module

public import IntegerMultBounds.MathlibTM2.M6.BitBandFlatStage
public import IntegerMultBounds.MathlibTM2.M6.BitRolePhaseCopy

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

private theorem decodeStage {V W J : ℕ} (e : Fin V ≃ Fin W) (n : Fin 9)
    (address : Fin J → (Nine.Axis ⊕ Nine.Axis → ℚ) → Fin V)
    (x : Fin 142081 → Fin W → ZMod 2) (out : Fin 142081 → Fin V → ZMod 2)
    (stage : ∀ j, readRoles (address j) out = (Piece.stage n).run (readRoles (address j) (fun i => x i ∘ e))) :
    ∃ y : Fin 142081 → Fin W → ZMod 2, (fun i => y i ∘ e) = out ∧
      ∀ j, readRoles (e ∘ address j) y = (Piece.stage n).run (readRoles (e ∘ address j) x) := by
  let y := fun i => out i ∘ e.symm
  have order : (fun i => y i ∘ e) = out := by
    funext i j
    exact congrArg (out i) (e.symm_apply_apply j)
  refine ⟨y,order,?_⟩
  rw [← order] at stage
  exact stage

/-- The cutoff stage preserves the role COPY encoding on the live tapes and
implements the complete stage at each spectator in that encoding. -/
theorem roleRecordBandStage {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (t T : ℕ) (fan : Fin (142081+2) ↪ Fin t) (place : Fin t ↪ Fin T) (src : Fin 10 ↪ Fin T)
      (P : Type) (host : P → Pr P T Q prime U) (code : Pr P T Q prime U)
      (seed : CutoffNodeInput → Stacks t prime) (r k : ℕ) (C : ℝ) (setupRate : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ),
      LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells seed ∧ (∀ i j, place i ≠ src j) ∧
      ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      let w := c.w+1
      let W := c.B*prime^(64*(w*64))*c.stageFactor
      ∀ (x : Fin 142081 → Fin (volume (prime^w) (phaseRole c)) → ZMod 2) u S, HelperFan (fan.trans place) (fun i => x i ∘ roleCopyAddress c) S →
      (∀ j, (∀ i, fan i ≠ j) → S.L (place j) = (seed c).L j ∧ S.R (place j) = (seed c).R j) →
      (∀ i, S.R (src i) = sweepSeedWords c i) →
      (∀ j, (∀ i, place i ≠ j) → (∀ i, src i ≠ j) → S.L j = [] ∧ S.R j = []) →
      ∃ z F m y, Exec host code (mk u S) m (mk z F) ∧
        z.user = u.user ∧ HelperFan (fan.trans place) (fun i => y i ∘ roleCopyAddress c) F ∧
        (∀ j : Fin W, let address := fun v => roleCopyAddress c ((flatWindowEquiv w W (windowState w v,j)).cast c.sweepVolume)
          readRoles address y = (Piece.stage n).run (readRoles address x)) ∧
        ∀ js, js.Nodup → (m : ℝ)+tapeCharge cleanupWeight (frameSlots (fan.trans place)) F+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+(r*c.cells+k*LeafCore.coreCost c.cells w+
          bandStagePrice n D R pack setupRate base swaps c : ℕ)+
          C*c.cells*(w : ℝ)^M8.Machine.BudgetBound.tau+tapeCharge cleanupWeight (frameSlots (fan.trans place)) S := by
  obtain ⟨states,compile⟩ := recordFlatBandStage (U := U) n
  refine ⟨states,?_⟩
  intro Q fits
  obtain ⟨minimum,leaf,build⟩ := compile fits
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨t,T,fan,place,src,P,host,code,seed,r,k,C,setupRate,base,swaps,pack,load,apart,execute⟩ := build D large
  refine ⟨t,T,fan,place,src,P,host,code,seed,r,k,C,setupRate,base,swaps,pack,load,apart,?_⟩
  intro c blocks root rows label band R enough w W x u S live stock words empty
  let e := roleCopyAddress c
  obtain ⟨z,F,m,out,exec,user,done,stage,paid⟩ := execute c blocks root rows label band R enough
    (fun i => x i ∘ e) u S live stock words empty
  obtain ⟨y,order,act⟩ := decodeStage e n (fun j v => (flatWindowEquiv w W (windowState w v,j)).cast c.sweepVolume)
    x out stage
  refine ⟨z,F,m,y,exec,user,?_,act,paid⟩
  rw [order]
  exact done

end IntegerMultBounds.MathlibTM2.M6.BitNode
