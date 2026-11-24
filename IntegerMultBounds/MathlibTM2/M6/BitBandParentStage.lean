module

public import IntegerMultBounds.MathlibTM2.M6.BitBandRestoredStage
public import IntegerMultBounds.MathlibTM2.M6.BitCompactParentStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Construct the packing archive from parent words and execute the restored cutoff-band stage. -/
theorem parentBandStage {U : Type} (n : Fin 9) :
    let count := invocationCounts (selectedPhaseSchedule false).1.length (selectedPhaseSchedule true).1.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (T : ℕ) (fan : Fin (142081+2) ↪ Fin T) (Label : Type),
    let scratch := Fin.castAddEmb LeafCore.small (n := T+273)
    let owner := (Fin.castAddEmb 273 (n := T)).trans scratch
    let stage := Fin.natAddEmb 80 (m := (T+273)+LeafCore.small)
    let H := 80+((T+273)+LeafCore.small)
    ∃ (host : Label → Pr Label H Q prime U) (code : Pr Label H Q prime U) (setupRate : ℕ) (base swaps : StageRun → ℕ) (packRate : ℝ) (setup : Pr Empty (T+7) Q prime U),
    ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff →
      let w := c.w
      let W := c.stageWidth
      let V := (prime^(w+1))^16*W
      ∀ R : ℝ, leaf ≤ R →
      let price := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R c.cutoff (c.depth-(c.path.length+1)) (scheduledChild prime c.node ⟨i,h⟩) else 0
      ∀ shared : Stacks (142081+2) prime, ∃ initial : Stacks T prime, embStk fan initial = shared ∧
      PhaseSeedExec setup fan (160*(count 0+count 1+count 2)) c initial 960 ∧
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan ((fan.trans owner).trans stage) x S →
      ParentArchiveInput c.node w (embStk (archiveSetupPlacement 80 T LeafCore.small) S) →
      (∀ j : Fin LeafCore.small, S.L (stage (j.natAdd (T+273))) = [] ∧ S.R (stage (j.natAdd (T+273))) = []) →
      (∀ j, (∀ h, fan h ≠ j) → S.L (stage (owner j)) = initial.L j ∧ S.R (stage (owner j)) = initial.R j) →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧ HelperFan ((fan.trans owner).trans stage) y F ∧
        RestoredBorrowedStage n (w+1) c.B c.stageFactor x y ∧
        ∀ js : List (Fin H), js.Nodup →
          ((t+tapeCharge cleanupWeight (frameSlots fan) (embStk (owner.trans stage) F) : ℕ) : ℝ)+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+(⌈packRate*((V : ℝ)*((w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊ : ℝ)+
            (setupRate*c.cells+(stageRuns.map (fun j => (base j+swaps j*swapVolumeRate w)*V)).sum : ℕ)+(((List.range' (stageChildStart n) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map price).sum+
              tapeCharge cleanupWeight (frameSlots fan) (embStk (owner.trans stage) S) : ℕ) := by
  intro count
  obtain ⟨states,build⟩ := restoredBandStage (U := U) n
  let headerStates := (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)
  refine ⟨max states headerStates,?_⟩
  intro Q capacity
  obtain ⟨minimum,leaf,compile⟩ := build ((le_max_left ..).trans capacity)
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨T,fan,Label,host,code,base,swaps,packRate,workers,run⟩ := compile D large
  refine ⟨T,fan,Label,?_⟩
  intro scratch owner stage H
  let table := fun g : Label => embProg stage id (host g)
  let reserve := tapeCharge cleanupWeight (frameSlots fan)
  let stock := fun S : Stacks H prime => reserve (embStk (owner.trans stage) S)
  obtain ⟨setupRate,loader⟩ := parentArchiveThenWithCharge (U := U) ((le_max_right states headerStates).trans capacity)
  obtain ⟨setup,prepare⟩ := loader table (fun G price => price-stock G)
  refine ⟨table,setup.seq (embProg stage id code),setupRate,base,swaps,packRate,workers,?_⟩
  intro c blocks root rows label band w W V R enough price shared
  obtain ⟨initial,view,init,execute⟩ := run c blocks root rows label band R enough shared
  refine ⟨initial,view,init,?_⟩
  intro x u S live archive empty fresh
  let packing := ⌈packRate*((V : ℝ)*((w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊
  let children := ((List.range' (stageChildStart n) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map price).sum
  let localWork := (stageRuns.map (fun j => (base j+swaps j*swapVolumeRate w)*V)).sum
  let charge := packing+localWork+children
  let post := fun F => ∃ y, HelperFan ((fan.trans owner).trans stage) y F ∧ RestoredBorrowedStage n (w+1) c.B c.stageFactor x y
  obtain ⟨z,F,t,exec,paid,user,y,ready,act⟩ := prepare c.node w c.B c.rowsPerStage c.width c.rows c.label c.stagePositive u S archive
    (embProg stage id code) ((charge : ℝ)+stock S) post (by
      intro v D headers keep leaf
      have held : stock D = stock S := by
        have left : D.L ∘ (owner.trans stage) = S.L ∘ (owner.trans stage) := funext fun j => (keep j).1
        have right : D.R ∘ (owner.trans stage) = S.R ∘ (owner.trans stage) := funext fun j => (keep j).2
        simp only [stock,reserve,tapeCharge,embStk,left,right]
      obtain ⟨z,F,m,exec,bill,user,out⟩ := chargedStageAfterSetup fan host code _ initial charge
        (RestoredBorrowedStage n (w+1) c.B c.stageFactor x) x reserve S live empty fresh (by
          intro v D live headers clean free
          obtain ⟨z,F,m,y,exec,user,ready,act,bill⟩ := execute x v D live headers clean free
          refine ⟨z,F,m,y,exec,?_,user,ready,act⟩
          intro js nd
          exact roundPacking (bill js nd)) v D headers keep leaf
      refine ⟨z,F,m,exec,?_,user,out⟩
      intro js nd
      have h := bill js nd
      change ((m+stock F : ℕ) : ℝ)+_ ≤ _+((charge+stock D : ℕ) : ℝ) at h
      rw [held] at h
      push_cast at h
      linarith)
  refine ⟨z,F,t,y,exec,user,ready,act,?_⟩
  intro js nd
  have h := paid js nd
  change (t : ℝ)+_ ≤ _+((setupRate*V : ℕ) : ℝ)+(_-stock F) at h
  change ((t+stock F : ℕ) : ℝ)+_ ≤ _+packing+((setupRate*c.cells+localWork : ℕ) : ℝ)+((children+stock S : ℕ) : ℝ)
  rw [show V = c.cells from c.stageCells] at h
  dsimp only [charge] at h
  push_cast at h ⊢
  rw [← show cleanupWeight = (fun l r => 4*l.length+2*r.length+4) from rfl] at h
  linarith only [h]

end IntegerMultBounds.MathlibTM2.M6.BitNode
