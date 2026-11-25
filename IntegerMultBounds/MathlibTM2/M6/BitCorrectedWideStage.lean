module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideStage
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCorrectionFan

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance correctedWideStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

noncomputable def correctedWideStates (stage : Fin 9) : ℕ :=
  (compactCorrectedFanWorker stage).choose

/-- Correct the installed wide stage on entry and exit to obtain its action on borrowed stage coordinates. -/
theorem correctedWideStage {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (installed : WideStageOn blocks stage registers directory counters split temp buffer D R dst host) :
    ∃ space : ℕ, correctedWideStates stage ≤ Q →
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
    ∃ code rate coreRate,
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun phase j => stagePhaseChild stage phase (invocationPart j)
      p.cutoff < p.w+1 →
      (∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child phase j i)) →
      let V := (prime^(p.w+1))^16*p.stageWidth
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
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
        ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan (full.trans outer) x S →
        (∀ i : Fin 142081, let j := outer (full (i.castAdd 2)); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        (∀ j, (∀ i, full i ≠ j) → S.L (outer j) = initial.L j ∧ S.R (outer j) = initial.R j) →
        (∀ i : Fin 4, S.R ((chart (i.castAdd 2)).castAdd _) = stageChartWords (p.w+1) (p.idleWidth*142080) true i) →
        S.R ((chart 4).castAdd _) = [] → S.R ((chart 5).castAdd _) = [] →
        (∀ i, i.val ≠ 24 → S.L ((entry i).castAdd _) = [] ∧ S.R ((entry i).castAdd _) = []) →
        (∀ i, i.val ≠ 24 → S.L ((ret i).castAdd _) = [] ∧ S.R ((ret i).castAdd _) = []) →
        (∀ j : Fin (24+K), S.L (j.natAdd A) = [] ∧ S.R (j.natAdd A) = []) →
        ∃ z G t y, Exec table code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (rate*V+coreRate*LeafCore.coreCost V (p.w+1)+price) ∧ HelperFan (full.trans outer) y G ∧
          (∀ i : Fin 142081, let j := outer (full (i.castAdd 2)); cleanupWeight (G.L j) (G.R j) ≤ 2*V+4) ∧
          (∀ j : Fin (24+K), G.L (j.natAdd A) = [] ∧ G.R (j.natAdd A) = []) ∧
          (∀ l, (∀ i, mid (full i) ≠ l) → (∀ i, entry i ≠ l) → (∀ i, ret i ≠ l) →
            G.L (l.castAdd _) = S.L (l.castAdd _) ∧ G.R (l.castAdd _) = S.R (l.castAdd _)) ∧
          ∀ (b : Fin p.B) (t : Fin p.stageFactor) (g : LabelPadding.Label 64 (p.w+1)), borrowedStageRead stage b t g y = (Piece.stage stage).run (borrowedStageRead stage b t g x) := by
  obtain ⟨space,correct⟩ := (compactCorrectedFanWorker stage).choose_spec
  refine ⟨space,?_⟩
  intro cap caller regs fields count bank r cut
  obtain ⟨Z,fan,external,parent,F,body,worker,work,bound,fp,fe,ep,run⟩ := installed
  let place := (Fin.castAddEmb 273 (n := Z)).trans (Fin.castAddEmb LeafCore.small)
  let host := fun f => embProg place id (body f)
  refine ⟨Z,fan,external,parent,F,host,work,?_⟩
  intro pad _ full
  refine ⟨bound,fp,fe,ep,?_⟩
  intro A K mid entry ret chart room ea ra ca ec rc re outer table
  obtain ⟨code,rate,coreRate,execute⟩ := correct host worker full mid entry ret chart cap room ea ra ca ec rc re
  refine ⟨code,rate,coreRate,?_⟩
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide recurse V time price initial headers blank ctrl tmp vacant x u S live compact stock words ht hs entryFree retFree free
  have width : (prime^(p.w+1))^112*(p.idleWidth*142080) = p.stageWidth := by
    rw [← p.stageTail]
    simp only [CutoffNodeInput.stageWidth,Nat.mul_assoc]
  have positive : 0 < p.stageWidth := width ▸ Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos p.idlePositive (by decide))
  apply execute p.w p.B p.stageFactor positive price initial _ x u S live compact stock (words 0) _ (words 2) (words 3) ht hs entryFree retFree free
  · intro a v L rep weight same
    have runtime := ctrl.restore (F := embStk place L) (fun j => same _ (fun i => place.injective.ne (fp i j)))
      (fun j => (same _ (fun i => place.injective.ne (fe i j))).2)
    obtain ⟨q,E,m,b,start,user,bill,⟨out,packed⟩,frame,act⟩ := run localRate leafRate localRoom leafRoom p pos rows align off wide recurse a v L rep weight
      (fun i j => (same _ (fun h => pad.injective.ne (borrowedHeaders_apart i j (fan h)).symm)).2.trans (headers i j))
      (fun j => by
        have h := same (j.natAdd (Z+273)) (fun i eq => by
          have v := congrArg Fin.val eq
          change ((fan i).castAdd 273).val = Z+273+j.val at v
          omega)
        exact ⟨h.1.trans (blank j).1,h.2.trans (blank j).2⟩)
      runtime ((same _ (fun i => place.injective.ne (fe i 4))).1.trans tmp)
      (fun j ho hp he => by
        have h := same _ (fun i => place.injective.ne (ho i))
        exact ⟨h.1.trans (vacant j ho hp he).1,h.2.trans (vacant j ho hp he).2⟩)
    exact ⟨q,E,m,b,start,user,bill,out,packed,frame,act⟩
  · change S.R ((chart 1).castAdd _) = binSyms p.stageWidth.size p.stageWidth
    rw [← width]
    exact words 1

end IntegerMultBounds.MathlibTM2.M6.BitNode
