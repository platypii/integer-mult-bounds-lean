module

public import IntegerMultBounds.MathlibTM2.M6.BitBandInvocationCost

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Run all 160 borrowed invocations, including archive setup and final restoration,
with a common recursive budget for the stage's consecutive child slots. -/
theorem restoredBandStage {U : Type} (n : Fin 9) :
    let count := invocationCounts (selectedPhaseSchedule false).1.length (selectedPhaseSchedule true).1.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (T : ℕ) (fan : Fin (142081+2) ↪ Fin T) (Label : Type),
    let scratch := Fin.castAddEmb LeafCore.small (n := T+273)
    let owner := (Fin.castAddEmb 273 (n := T)).trans scratch
    let H := (T+273)+LeafCore.small
    ∃ (host : Label → Pr Label H Q prime U) (code : Pr Label H Q prime U) (base swaps : StageRun → ℕ) (packRate : ℝ) (setup : Pr Empty (T+7) Q prime U),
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
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan (fan.trans owner) x S →
      (∀ i j, S.R (scratch (borrowedHeaders T i j)) =
        (Routines.hdr (helperAdjacentView (w+1) 1 (c.B*prime^(64*((w+1)*64))*c.stageFactor) i) j).map bitSymbol) →
      (∀ j : Fin LeafCore.small, S.L (j.natAdd (T+273)) = [] ∧ S.R (j.natAdd (T+273)) = []) →
      (∀ j, (∀ h, fan h ≠ j) → S.L (owner j) = initial.L j ∧ S.R (owner j) = initial.R j) →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧ HelperFan (fan.trans owner) y F ∧
        RestoredBorrowedStage n (w+1) c.B c.stageFactor x y ∧
        ∀ js : List (Fin H), js.Nodup →
          ((t+tapeCharge cleanupWeight (frameSlots fan) (embStk owner F) : ℕ) : ℝ)+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+packRate*((V : ℝ)*((w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)+
            ((stageRuns.map (fun j => (base j+swaps j*swapVolumeRate w)*V)).sum : ℕ)+(((List.range' (stageChildStart n) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map price).sum+
              tapeCharge cleanupWeight (frameSlots fan) (embStk owner S) : ℕ) := by
  intro count
  classical
  have weightEq : cleanupWeight = (fun l r => 4*l.length+2*r.length+4) := rfl
  choose qs compile using fun j : StageRun => pricedBandInvocation (U := U) n j
  refine ⟨max (Finset.univ.sup qs) columnCapacity,?_⟩
  intro Q cap
  choose minimum leaf build using fun j => compile j
    ((Finset.le_sup (Finset.mem_univ j)).trans ((le_max_left ..).trans cap))
  have bound (f : StageRun → ℝ) (j) : f j ≤ ∑ k, |f k| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (f k)) (Finset.mem_univ j))
  refine ⟨∑ j, |minimum j|,∑ j, |leaf j|,?_⟩
  intro D large
  choose ts owners P worker call loaders base swaps prepare using fun j => build j D ((bound minimum j).trans large)
  let observed := (List.finRange (142081+2)).reverse
  have unique : observed.Nodup := List.nodup_reverse.2 (List.nodup_finRange _)
  obtain ⟨T,fan,banks,cover,apart,assemble⟩ := allocatedArchiveSweepWithCharge n ts owners ⟨observed,unique⟩
  refine ⟨T,fan,Σ j, P j,?_⟩
  intro scratch owner H
  let inner := fun g : (j : StageRun) × P j => embProg (banks g.1) (Sigma.mk g.1) (worker g.1 g.2)
  let host := fun g => embProg owner id (inner g)
  obtain ⟨packRate,make⟩ := assemble ((le_max_right ..).trans cap) worker
  obtain ⟨code,execute⟩ := make call
  let calls := count 0+count 1+count 2
  have schedule : ∃ first rest, stageRuns = first::rest := by
    cases eq : stageRuns with
    | nil => have h := stageRuns_length; rw [eq, List.length_nil] at h; omega
    | cons i xs => exact ⟨i,xs,rfl⟩
  obtain ⟨first,rest,order⟩ := schedule
  obtain ⟨setup,load⟩ := scheduledBankSeed first rest (order ▸ stageRuns_nodup)
    (fun i => order ▸ mem_stageRuns i) 6 ts (fun _ => calls) fan owners banks cover apart loaders
  refine ⟨host,code,base,swaps,packRate,setup,?_⟩
  intro c blocks root rows label band w W V R enough price shared
  have positive : 0 < V := by
    rw [show V = c.cells from c.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos c.idlePositive (by decide))
  have slots {N : ℕ} (ports : Fin (142081+2) ↪ Fin N) : observed.map ports = frameSlots ports := by
    simp only [observed,List.map_reverse,frameSlots]
  choose seeds _ init steps using fun j => prepare j c blocks root rows label band shared
  let work := fun j => (base j+swaps j*swapVolumeRate w)*V
  obtain ⟨initial,view,stored,stage⟩ := execute (w+1) c.B c.stageFactor positive work price shared seeds (fun j => by
    intro a v S live fresh
    obtain ⟨z,F,t,out,exec,user,paid,done,effect⟩ := steps j R ((bound leaf j).trans enough) a v S live fresh
    refine ⟨z,F,t,out,exec,?_,user,done,effect⟩
    intro js nd
    rw [slots,Nat.add_comm (work j)]
    simpa only [work,V,W,w,CutoffNodeInput.stageWidth,weightEq,price] using paid js nd)
  refine ⟨initial,view,?_,?_⟩
  · have h := load c seeds initial stored init
    rw [← order,List.map_const',stageRuns_length,List.sum_replicate_nat] at h
    exact h
  intro x u S ready headers clean free
  obtain ⟨z,F,t,y,exec,paid,user,out,act⟩ := stage x u S ready headers clean free
  refine ⟨z,F,t,y,exec,user,out,act,?_⟩
  intro js nd
  have h := paid js nd
  simpa only [slots,work,max_eq_right (show 1 ≤ w+1 by omega),weightEq,V,W,w,owner,scratch,CutoffNodeInput.stageWidth] using h

end IntegerMultBounds.MathlibTM2.M6.BitNode
