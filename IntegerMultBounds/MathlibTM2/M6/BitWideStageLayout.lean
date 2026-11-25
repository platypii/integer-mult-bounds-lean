module

public import IntegerMultBounds.MathlibTM2.M6.BitWideStageHeaders

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode

/-- Four consecutive banks: the stage, its two chart workspaces, and the six chart tapes. -/
structure ChartBanks (a b c : ℕ) where
  work : Fin a ↪ Fin (((a+b)+c)+6)
  enter : Fin b ↪ Fin (((a+b)+c)+6)
  leave : Fin c ↪ Fin (((a+b)+c)+6)
  chart : Fin 6 ↪ Fin (((a+b)+c)+6)
  enterWork : ∀ i j, enter i ≠ work j
  leaveWork : ∀ i j, leave i ≠ work j
  chartWork : ∀ i j, chart i ≠ work j
  enterChart : ∀ i j, enter i ≠ chart j
  leaveChart : ∀ i j, leave i ≠ chart j
  leaveEnter : ∀ i j, leave i ≠ enter j

def chartBanks (a b c : ℕ) : ChartBanks a b c := by
  let front := (Fin.castAddEmb c (n := a+b)).trans (Fin.castAddEmb 6)
  refine ⟨(Fin.castAddEmb b).trans front,(Fin.natAddEmb a).trans front,
    (Fin.natAddEmb (a+b)).trans (Fin.castAddEmb 6),Fin.natAddEmb ((a+b)+c),?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro i j eq
    have h := congrArg Fin.val eq
    simp only [front,Function.Embedding.trans_apply,Fin.castAddEmb_apply,Fin.natAddEmb_apply,
      Fin.val_castAdd,Fin.val_natAdd] at h
    omega

open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Set up the stage directly in its archive suffix. Its owner tapes and its
leaf workspace retain their initial stacks. -/
theorem setupWideStageLayout {P U : Type} {Z L B K E R Q T : ℕ}
    (external : Fin 7 ↪ Fin Z) (parent : Fin T ↪ Fin Z) (apart : ∀ i j, external i ≠ parent j)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T) (count : Fin 9 ↪ Fin T) (tmp buf : Fin T) :
    let localBanks := chartBanks (80+((Z+273)+L)) B B
    let A := (((80+((Z+273)+L))+B)+B)+6
    let banks := chartBanks (A+(24+K)) E R
    let front := (Fin.castAddEmb (24+K) (n := A)).trans banks.work
    let group := localBanks.work.trans front
    let stage := (Fin.natAddEmb 80).trans group
    let base := ((Fin.castAddEmb 273 (n := Z)).trans (Fin.castAddEmb L)).trans stage
    let archive := (archiveSetupPlacement 80 Z L).trans group
    let inner := localBanks.chart.trans front
    ∀ (body : P → Pr P _ Q prime U) (source : Fin 9 → Fin _), (∀ i j, archive i ≠ source j) →
    (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q →
    ∃ code rate, ∀ (p : CutoffNodeInput) u S,
      (∀ i, S.R (source i) = sweepSeedWords p i.succ) →
      (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
      MoveControls p r fields cut count tmp buf (embStk (parent.trans base) S) →
      (∀ i, S.R (banks.chart i) = []) → (∀ i, S.R (inner i) = []) →
      (∀ i, S.R (base (external i)) = []) →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*p.cells+8*(S.R (base (parent cut))).length+6) ∧
        WideStageHeaders p (fun i j => stage ((borrowedHeaders Z i j).castAdd L)) banks.chart inner
          (external.trans base) (parent.trans base) r fields cut count tmp buf F ∧
        (∀ j, (∀ i, external i ≠ j) → F.L (base j) = S.L (base j) ∧ F.R (base j) = S.R (base j)) ∧
        (∀ j : Fin L, let l := stage (j.natAdd (Z+273)); F.L l = S.L l ∧ F.R l = S.R l) ∧
        ∀ j, (∀ i, archive i ≠ j) → (∀ i : Fin 4, banks.chart (i.castAdd 2) ≠ j) →
          (∀ i : Fin 4, inner (i.castAdd 2) ≠ j) → (∀ i : Fin 4, base (external (i.castAdd 3)) ≠ j) →
          base (external 6) ≠ j → F.L j = S.L j ∧ F.R j = S.R j := by
  intro localBanks A banks front group stage base archive inner body source away cap
  have flatGroup i j : banks.chart i ≠ group j := banks.chartWork i _
  have innerGroup i j : inner i ≠ group j := front.injective.ne (localBanks.chartWork i j)
  have ar j i : base j ≠ archive i := group.injective.ne ((archiveSetupPlacement_frame i).1 j).symm
  obtain ⟨code,rate,setup⟩ := wideStageHeaders body archive banks.chart inner (external.trans base)
    (parent.trans base) r fields cut count tmp buf source away cap (fun i j => flatGroup i _)
    (fun i j => innerGroup i _) (fun i j => banks.chartWork i _) (fun i j => ar _ j)
    (fun i j => (flatGroup j _).symm) (fun i j => (innerGroup j _).symm)
    (fun i j => ar _ j) (fun i j => (flatGroup j _).symm) (fun i j => (innerGroup j _).symm)
    (fun i j => base.injective.ne (apart j i).symm)
  refine ⟨code,rate,?_⟩
  intro p u S words vacant controls f c d
  obtain ⟨z,F,n,exec,user,bill,ready,frame⟩ := setup p u S words vacant controls f c d
  have header i j : archive (borrowedHeaders 80 i j) = stage ((borrowedHeaders Z i j).castAdd L) :=
    congrArg group (archiveSetupPlacement_header 80 Z L i j)
  refine ⟨z,F,n,exec,user,bill,?_,?_,?_,frame⟩
  · exact ⟨fun i j => (header i j) ▸ ready.adjacent i j,ready.flatWords,ready.innerWords,ready.controls⟩
  · intro j off
    exact frame _ (fun i => (ar j i).symm) (fun i => flatGroup _ _) (fun i => innerGroup _ _)
      (fun i => base.injective.ne (off _)) (base.injective.ne (off _))
  · intro j l
    have disj (i : Fin Z) : base i ≠ l := by
      intro eq
      have h := congrArg Fin.val (stage.injective eq)
      change i.val = Z+273+j.val at h
      omega
    exact frame _ (fun i => group.injective.ne ((archiveSetupPlacement_frame i).2 j))
      (fun i => flatGroup _ _) (fun i => innerGroup _ _) (fun i => disj _) (disj _)

end IntegerMultBounds.MathlibTM2.M6.BitNode
