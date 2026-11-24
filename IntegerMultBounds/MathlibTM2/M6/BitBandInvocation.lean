module

public import IntegerMultBounds.MathlibTM2.M6.BitBandCopySweep
public import IntegerMultBounds.MathlibTM2.M6.BitCompactInvocationSeed
public import IntegerMultBounds.MathlibTM2.M6.BitCompactInvocation

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

private def BandComponent (U : Type) (stage : Fin 9) (run : StageRun) (part : Fin 3)
    (count : ℕ) (slot : Fin count → Fin nodeChildren5.length) (fixed : ℕ) : Prop :=
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (N : ℕ) (fan : Fin (142081+2) ↪ Fin N) (R : Type) (host : R → Pr R N Q prime U)
        (code : Pr R N Q prime U) (setup : Pr Empty (N+7) Q prime U) (rate base swaps : Fin count → ℕ),
      ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
      ∀ shared : Stacks (142081+2) prime, ∃ prepared : Stacks N prime, embStk fan prepared = shared ∧
      PhaseSeedExec setup fan count p prepared ∧
      let V := (prime^(p.w+1))^16*p.stageWidth
      let bill := fun j : Fin count =>
        let child := scheduledChild prime p.node (slot j)
        cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child+
          rate j*V+(base j+swaps j*swapVolumeRate p.w)*V+fixed
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
        (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
        ∃ z F t out, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
            ((List.ofFn bill).sum+1+tapeCharge cleanupWeight (frameSlots fan) S) ∧
          HelperFan fan out F ∧ InvocationComponentEffect stage run (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor part x out

private theorem bandMoveComponent {U : Type} (stage : Fin 9) (run : StageRun) (b : Bool) :
    BandComponent U stage run (if b then 2 else 0) (selectedPhaseSchedule b).1.length
      (fun j => phaseChildPositions.choose (stage,run,selectedPhaseIndex b j)) 341 := by
  obtain ⟨states,compile⟩ := selectedBandPhase (U := U) stage run b
  refine ⟨states,?_⟩
  intro Q room
  obtain ⟨minimum,leaf,build⟩ := compile room
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨N,fan,R,host,code,setup,rate,base,swaps,prepare⟩ := build D large
  refine ⟨N,fan,R,host,code,setup,rate,base,swaps,?_⟩
  intro p blocks root rows label band shared
  obtain ⟨seed,view,init,execute⟩ := prepare p blocks root rows label band shared
  refine ⟨seed,view,init,?_⟩
  intro V bill x u S live fresh
  obtain ⟨z,F,t,exec,user,paid,out⟩ := execute x u S live fresh
  refine ⟨z,F,t,_,exec,user,paid,out,?_⟩
  cases b <;> rfl

/-- Execute the two selected MOVE phases and their intervening COPY sweep as one borrowed invocation. -/
theorem selectedBandInvocation {U : Type} (stage : Fin 9) (run : StageRun) :
    let count := invocationCounts (selectedPhaseSchedule false).1.length (selectedPhaseSchedule true).1.length
    let slot := invocationChildren stage run (selectedPhaseIndex false) (selectedPhaseIndex true)
    let fixed := invocationSlots (α := fun _ => ℕ) 341 653 341
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ (minimum : ℝ) (leaf : Fin 3 → ℝ), ∀ D, minimum ≤ D →
      ∃ (T : ℕ) (fan : Fin (142081+2) ↪ Fin T) (P : Type) (host : P → Pr P T Q prime U)
        (code : Pr P T Q prime U) (setup : Pr Empty (T+7) Q prime U)
        (rate base swaps : ∀ j, Fin (count j) → ℕ),
      ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
      ∀ shared : Stacks (142081+2) prime, ∃ prepared : Stacks T prime, embStk fan prepared = shared ∧
      PhaseSeedExec setup fan (count 0+count 1+count 2) p prepared 6 ∧
      let V := (prime^(p.w+1))^16*p.stageWidth
      let bill := fun j => (List.ofFn (fun i : Fin (count j) =>
        cutoffTreeBudget D (leaf j) p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (slot j i))+
        rate j i*V+(base j i+swaps j i*swapVolumeRate p.w)*V+fixed j)).sum+1
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
        (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
        ∃ z F t out, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
            (bill 0+(bill 1+bill 2)+tapeCharge cleanupWeight (frameSlots fan) S) ∧
          HelperFan fan out F ∧ BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor run x out := by
  intro count slot fixed
  let _ := BinaryRadixEqualShared.supplierNet
  classical
  have parts : ∀ j, BandComponent U stage run j (count j) (slot j) (fixed j) :=
    invocationSlots (α := fun j => BandComponent U stage run j (count j) (slot j) (fixed j))
      (bandMoveComponent stage run false) (selectedBandCopySweep stage run) (bandMoveComponent stage run true)
  choose states compile using parts
  refine ⟨Finset.univ.sup states,?_⟩
  intro Q room
  choose minimum leaf build using fun j => compile j ((Finset.le_sup (Finset.mem_univ j)).trans room)
  refine ⟨∑ j, |minimum j|,leaf,?_⟩
  intro D large
  have enough (j) : minimum j ≤ D := ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (minimum i)) (Finset.mem_univ j))).trans large
  choose N owners R body programs loaders rate base swaps prepare using fun j => build j D (enough j)
  obtain ⟨T,fan,bank,_,cover,apart,assemble⟩ := compactInvocation_host stage run N owners
  obtain ⟨code,go⟩ := assemble body programs
  obtain ⟨setup,load⟩ := invocationSeed N count fan owners bank cover apart loaders
  let host := fun g : (j : Fin 3) × R j => embProg (bank g.1) (Sigma.mk g.1) (body g.1 g.2)
  refine ⟨T,fan,_,host,code,setup,rate,base,swaps,?_⟩
  intro p blocks root rows label band shared
  choose seed views init execute using fun j => prepare j p blocks root rows label band shared
  obtain ⟨prepared,view,stock,step⟩ := go (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor shared seed
  refine ⟨prepared,view,load p seed prepared stock init,?_⟩
  intro V bill
  exact step bill execute

end IntegerMultBounds.MathlibTM2.M6.BitNode
