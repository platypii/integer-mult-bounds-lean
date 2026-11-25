module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteCopy
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledPhasePlacement

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Execute an installed COPY window from the shared owner bank, with two
fresh counter tapes. The scheduled child occurs once in its price. -/
theorem preparedSiteCopy (stage : Fin 9) (phase : StageRun) (j : CopyIndex) :
    let spec := basisOccurrence (.inl j)
    let ix : NodeIntervalSite := .inl (stage,phase,.inl j)
    let life := Copy.lifecycles[j.val]
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)) (basisRate states : ℕ),
    ∀ {P U : Type} {T Q : ℕ} (intervals : NodeIntervalSite → Pr P T Q prime U)
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T)
      (ports : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
      (base : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
      (out : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned fan localFan : Fin (142081+2) ↪ Fin T)
      (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (entry : P),
    let work := scalarWindowWork a b (ports ix) (base ix) (out ix) fan
    let ctr := (Fin.natAddEmb 142081 (m := 2)).trans localFan
    (∀ i : Fin 142081, localFan (i.castAdd 2) = fan (i.castAdd 2)) →
    (∀ i, ctr i ∉ Set.range fan ∧ ctr i ∉ Set.range a ∧ ctr i ∉ Set.range b ∧
      ctr i ∉ Set.range (ports ix) ∧ ctr i ∉ Set.range (base ix) ∧ ctr i ∉ Set.range (out ix) ∧
      ctr i ∉ Set.range fixed ∧ ctr i ∉ Set.range returned ∧ ctr i ∉ Set.range aux) →
    [fan ((1 : Fin 2).natAdd 142081),ctr 1,aux 0,aux 1].Nodup →
    (∀ k, k ∉ Set.range fixed → k ∉ Set.range returned → k ∈ slots) →
    SiteBasisLayout A B a b (ports ix) (base ix) (out ix) fan (spec.owner stage phase) →
    (∀ k, fixed k ∉ Set.range a ∧ fixed k ∉ Set.range fan) →
    (∀ k, returned k ∉ Set.range a ∧ returned k ∉ Set.range fan) →
    (∀ k, aux k ∉ Set.range a ∧ aux k ∉ Set.range fan) →
    (∀ k, k ≠ rowSource → base ix k ∉ Set.range fan) → (∀ k, out ix k ∉ Set.range fan) →
    (∀ k, aux k ∉ work) →
    states ≤ Q → stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
    stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q →
    ∀ (host : P → Pr P T Q prime U), ∃ (code : Pr P T Q prime U), ∀ (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ), ScheduledIntervalsRun host intervals entry ports base fixed out returned aux slots setup swaps →
    ∀ rate, 600 ≤ rate →
    let loadRate := 13*(75*142088+6)
    let r := rate+loadRate+(basisRate+78)
    ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    ∀ record dest q (initial : Fin V → ZMod 2) (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks T prime) parent (seed : Stacks T prime),
    (∀ i, S.L (ctr i) = [] ∧ S.R (ctr i) = []) → HelperFan fan x S →
    (∀ k : Fin 35, k ≠ 24 → S.L ((scheduledRecordPorts (ports ix)) k) = seed.L ((scheduledRecordPorts (ports ix)) k) ∧
      S.R ((scheduledRecordPorts (ports ix)) k) = seed.R ((scheduledRecordPorts (ports ix)) k)) →
    RecordReady (b := prime) (w := p.w) (W := W) (d := 16) (scheduledRecordPorts (ports ix))
      M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q initial seed →
    (∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports ix k) = [] ∧ S.R (ports ix k) = []) →
    SiteMoveReady (base ix) fixed (out ix) returned aux slots p rate S parent →
    CopyBasisWorkspace (p.w+1) W A a S → CopyBasisWorkspace (p.w+1) W B b S →
    S.L (aux 0) = [] → (∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ rate*p.cells) →
    ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (spec.child stage phase))+
        (setup ix r+swaps ix*swapVolumeRate p.w+basisRate+390+3*(rate+loadRate))*p.cells+
        13*(76*(life.targets.length+2)*V*142088+12)+142081*(rate*p.cells+14*V+19)+1+work.length*(rate*p.cells)+1+10*V.size+34) ∧
      ScalarWindowReturn fan (work++(List.finRange 2).map ctr) y 0 S F ∧
      CopyFanoutEffect stage phase.1 phase.2 life (List.getElem_mem ..) (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x y := by
  intro spec ix life
  obtain ⟨A,B,basisRate,states,install⟩ := installedSiteCopy stage phase j
  refine ⟨A,B,basisRate,states,?_⟩
  intro P U T Q intervals a b ports base fixed out returned fan localFan aux slots entry work ctr owners privateCtr
    distinct covers layout ff fr fa baseOff outOff auxOff room qa qb host
  obtain ⟨placed,workEq⟩ := layout.changeControls localFan owners (fun i =>
    ⟨(privateCtr i).2.1,(privateCtr i).2.2.1,(privateCtr i).2.2.2.1,
      (privateCtr i).2.2.2.2.1,(privateCtr i).2.2.2.2.2.1⟩)
  change scalarWindowWork a b (ports ix) (base ix) (out ix) localFan = work at workEq
  have away {k : Fin T} (outside : k ∉ Set.range fan) (fresh : ∀ i, ctr i ≠ k) : k ∉ Set.range localFan := by
    rintro ⟨l,rfl⟩
    induction l using Fin.addCases with
    | left i => exact outside ⟨_,(owners i).symm⟩
    | right i => exact fresh i rfl
  obtain ⟨body,run⟩ := install intervals a b ports base fixed out returned localFan aux slots entry covers placed
    (fun k => ⟨(ff k).1,away (ff k).2 (fun i eq => (privateCtr i).2.2.2.2.2.2.1 ⟨k,eq.symm⟩)⟩)
    (fun k => ⟨(fr k).1,away (fr k).2 (fun i eq => (privateCtr i).2.2.2.2.2.2.2.1 ⟨k,eq.symm⟩)⟩)
    (fun k => ⟨(fa k).1,away (fa k).2 (fun i eq => (privateCtr i).2.2.2.2.2.2.2.2 ⟨k,eq.symm⟩)⟩)
    (fun k hk => away (baseOff k hk) (fun i eq => (privateCtr i).2.2.2.2.1 ⟨k,eq.symm⟩))
    (fun k => away (outOff k) (fun i eq => (privateCtr i).2.2.2.2.2.1 ⟨k,eq.symm⟩))
    (workEq.symm ▸ auxOff) room qa qb
  obtain ⟨code,wrap⟩ := runCopyControls host body fan localFan (aux 0) (aux 1) owners (fun i => (privateCtr i).1) distinct
  refine ⟨code,?_⟩
  intro setup swaps table rate large loadRate r p blocks pos rows label wide D R smaller W M inst V
    record dest q initial x u S parent seed fresh live regs stored clean ready pre post tmp bounded
  apply wrap work V x u S _ _ (fun i h => (List.mem_filter.mp h).2 |> of_decide_eq_true |> fun h => h.1 ⟨i,rfl⟩)
    live fresh ready.tmp ready.saved
  intro v loaded
  let controls := (List.finRange 2).map ctr
  let E := {S with L := fun k => if k ∈ controls then [separator] else S.L k,
                   R := Function.update S.R (ctr 1) (binSyms V.size V)}
  have keep (k : Fin T) (off : ∀ i, ctr i ≠ k) : E.L k = S.L k ∧ E.R k = S.R k := by
    refine ⟨ite_eq_right ?_,Function.update_of_ne (Ne.symm (off 1)) ..⟩
    rintro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact off i eq
  have port k := keep (ports ix k) (fun i eq => (privateCtr i).2.2.2.1 ⟨k,eq.symm⟩)
  have row := ready.privateCopyControls ctr V p.stageCells large (fun i =>
    ⟨(privateCtr i).2.2.2.2.1,(privateCtr i).2.2.2.2.2.2.1,(privateCtr i).2.2.2.2.2.1,
      (privateCtr i).2.2.2.2.2.2.2.1,(privateCtr i).2.2.2.2.2.2.2.2⟩) (fun i => (fresh i).2)
  obtain ⟨z,F,n,y,exec,user,paid,rep,words,clear,effect,frame⟩ := run host setup swaps table rate large p blocks
    pos rows label wide D R smaller record dest q initial x v E parent seed loaded
    (fun k hk => ⟨(port _).1.trans (regs k hk).1,(port _).2.trans (regs k hk).2⟩) stored
    (fun k hk => ⟨(port k).1.trans (clean k hk).1,(port k).2.trans (clean k hk).2⟩) row
    (fun k hk h => by
      have same := keep (a k) (fun i eq => (privateCtr i).2.1 ⟨k,eq.symm⟩)
      simpa only [same.1,same.2] using pre k hk h)
    (fun k hk h => by
      have same := keep (b k) (fun i eq => (privateCtr i).2.2.1 ⟨k,eq.symm⟩)
      simpa only [same.1,same.2] using post k hk h)
    ((keep (aux 0) (fun i eq => (privateCtr i).2.2.2.2.2.2.2.2 ⟨0,eq.symm⟩)).1.trans tmp)
    (fun k => by
      have same := keep (fan (k.castAdd 2)) (fun i eq => (privateCtr i).1 ⟨_,eq.symm⟩)
      simpa only [owners,same.1,same.2] using bounded k)
  exact ⟨z,F,n,y,exec,user,workEq ▸ paid,rep,words,workEq ▸ clear,
    workEq ▸ frame,effect⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
