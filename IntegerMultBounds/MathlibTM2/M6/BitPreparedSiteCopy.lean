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
    ∃ (code : Pr P T Q prime U), ∀ (host : P → Pr P T Q prime U) (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ), ScheduledIntervalsRun host intervals entry ports base fixed out returned aux slots setup swaps →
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
    let archive := binSyms (A := prime) p.root.width.size p.cutoff
    let X := moveRecordSeed p.w W archive [] []
    ∀ (start : Stacks T prime) (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks T prime) parent,
    (∀ i, start.L (ctr i) = [] ∧ start.R (ctr i) = []) →
    (∀ k ∈ work++(List.finRange 2).map ctr, S.L k = start.L k ∧ S.R k = start.R k) →
    HelperFan fan x S →
    (∀ k : Fin (rowSwapBlock.tapes+35), k.val ≠ 24 →
      start.L (ports ix k) = X.L k ∧ start.R (ports ix k) = X.R k) →
    SiteMoveReady (base ix) fixed (out ix) returned aux slots p rate S parent →
    CopyBasisWorkspace (p.w+1) W A a start → CopyBasisWorkspace (p.w+1) W B b start →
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
    distinct covers layout ff fr fa baseOff outOff auxOff room qa qb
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
  obtain ⟨code,wrap⟩ := runCopyControls body fan localFan (aux 0) (aux 1) owners (fun i => (privateCtr i).1) distinct
  refine ⟨code,?_⟩
  intro host setup swaps table rate large loadRate r p blocks pos rows label wide D R smaller W M inst V
    archive X start x u S parent blankCtr same live written ready basisA basisB tmp bounded
  have fresh i := same (ctr i) (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
  obtain ⟨seed,record,seedAt,scratch⟩ := writtenWindowRecord (ports ix) archive start written
  obtain ⟨pre,post,regs,clean⟩ := layout.windowEntry _ _ start S
    (fun k hk => same k (List.mem_append_left _ hk)) basisA basisB scratch
  have agree (k : Fin 35) (ne : k ≠ 24) := And.intro
    ((regs k ne).1.trans (seedAt k ne).1) ((regs k ne).2.trans (seedAt k ne).2)
  have free i := And.intro ((fresh i).1.trans (blankCtr i).1) ((fresh i).2.trans (blankCtr i).2)
  apply wrap host work V x u S _ _ (fun i h => (List.mem_filter.mp h).2 |> of_decide_eq_true |> fun h => h.1 ⟨i,rfl⟩)
    live free ready.tmp ready.saved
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
      (privateCtr i).2.2.2.2.2.2.2.1,(privateCtr i).2.2.2.2.2.2.2.2⟩) (fun i => (free i).2)
  obtain ⟨z,F,n,y,exec,user,paid,rep,words,clear,effect,frame⟩ := run host setup swaps table rate large p blocks
    pos rows label wide D R smaller _ _ _ _ x v E parent seed loaded
    (fun k hk => ⟨(port _).1.trans (agree k hk).1,(port _).2.trans (agree k hk).2⟩) record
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

private theorem copyWindowBill (child localRate targets rate tapes V : ℕ) (positive : 0 < V) :
    child+localRate*V+13*(76*(targets+2)*V*142088+12)+142081*(rate*V+14*V+19)+1+
      tapes*(rate*V)+1+10*V.size+34 ≤
    child+(localRate+13*(76*(targets+2)*142088+12)+142081*(rate+33)+tapes*rate+46)*V := by
  have size : V.size ≤ V := Nat.size_le.mpr Nat.lt_two_pow_self
  ring_nf
  omega

/-- Run the nine installed COPY windows on one dispatch table, starting from
their prepared headers. Every window clears its own counters and workspace. -/
theorem installedCopyPhaseRun (stage : Fin 9) (phase : StageRun) :
    let index := fun j : CopyIndex => (Sum.inl (stage,phase,Sum.inl j) : NodeIntervalSite)
    let spec := fun j : CopyIndex => basisOccurrence (.inl j)
    ∃ (A B : CopyIndex → List (FlatCoordinateSchedule.Op 16)) (basisRate states : CopyIndex → ℕ),
    ∀ {P U : Type} {T Q : ℕ} (intervals : NodeIntervalSite → Pr P T Q prime U)
      (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin T)
      (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin T)
      (ports : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
      (base : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
      (out : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned fan : Fin (142081+2) ↪ Fin T)
      (localFan : CopyIndex → Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (entry : P),
    let core := fun j => scalarWindowWork (a j) (b j) (ports (index j)) (base (index j)) (out (index j)) fan
    let ctr := fun j => (Fin.natAddEmb 142081 (m := 2)).trans (localFan j)
    let work := fun j => core j ++ (List.finRange 2).map (ctr j)
    (∀ j (i : Fin 142081), localFan j (i.castAdd 2) = fan (i.castAdd 2)) →
    (∀ j i, ctr j i ∉ Set.range fan ∧ ctr j i ∉ Set.range (a j) ∧ ctr j i ∉ Set.range (b j) ∧
      ctr j i ∉ Set.range (ports (index j)) ∧ ctr j i ∉ Set.range (base (index j)) ∧ ctr j i ∉ Set.range (out (index j)) ∧
      ctr j i ∉ Set.range fixed ∧ ctr j i ∉ Set.range returned ∧ ctr j i ∉ Set.range aux) →
    (∀ j, [fan ((1 : Fin 2).natAdd 142081),ctr j 1,aux 0,aux 1].Nodup) →
    (∀ k, k ∉ Set.range fixed → k ∉ Set.range returned → k ∈ slots) →
    (∀ j, SiteBasisLayout (A j) (B j) (a j) (b j) (ports (index j)) (base (index j)) (out (index j)) fan ((spec j).owner stage phase)) →
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) →
    (∀ j k, k ≠ rowSource → base (index j) k ∈ core j) → (∀ j k, out (index j) k ∈ core j) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ j, k ∉ work j) →
    (∀ j, states j ≤ Q ∧ stateCount (FlatCoordinateCleanSchedule.program (A j)) ≤ Q ∧
      stateCount (FlatCoordinateCleanSchedule.program (B j)) ≤ Q) →
    ∃ code : Pr P T Q prime U, ∀ (host : P → Pr P T Q prime U) (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ),
    ScheduledIntervalsRun host intervals entry ports base fixed out returned aux slots setup swaps →
    ∀ rate, 600 ≤ rate →
    ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let archive := binSyms (A := prime) p.root.width.size p.cutoff
    let X := moveRecordSeed p.w W archive [] []
    let loadRate := 13*(75*142088+6)
    let price := fun j : CopyIndex => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
      (scheduledChild prime p.node ((spec j).child stage phase))+
      (setup (index j) (rate+loadRate+(basisRate j+78))+swaps (index j)*swapVolumeRate p.w+
        basisRate j+390+3*(rate+loadRate)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*142088+12)+
        142081*(rate+33)+(core j).length*rate+46)*p.cells
    ∀ x u (S : Stacks T prime) (parent : CopyIndex → Stacks rowT prime), ScalarWindowReturn fan [] x 0 S S →
    (∀ j i, S.L (ctr j i) = [] ∧ S.R (ctr j i) = []) →
    (∀ j (k : Fin (rowSwapBlock.tapes+35)), k.val ≠ 24 →
      S.L (ports (index j) k) = X.L k ∧ S.R (ports (index j) k) = X.R k) →
    (∀ j, SiteMoveReady (base (index j)) fixed (out (index j)) returned aux slots p rate S (parent j)) →
    (∀ j, CopyBasisWorkspace (p.w+1) W (A j) (a j) S ∧ CopyBasisWorkspace (p.w+1) W (B j) (b j) S) →
    S.L (aux 0) = [] →
    ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n ((List.ofFn price).sum+1) ∧
      ScalarWindowReturn fan ((List.finRange Copy.lifecycles.length).flatMap work) y 0 S F ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y := by
  classical
  intro index spec
  choose A B basisRate states install using preparedSiteCopy stage phase
  refine ⟨A,B,basisRate,states,?_⟩
  intro P U T Q intervals a b ports base fixed out returned fan localFan aux slots entry core ctr work
    owners privateCtr distinct covers layout apart baseIn outIn common cap
  have mem j k : k ∈ core j ↔ k ∉ Set.range fan ∧ (k ∈ Set.range (a j) ∨ k ∈ Set.range (b j) ∨
      k ∈ Set.range (ports (index j)) ∨ k ∈ Set.range (base (index j)) ∨ k ∈ Set.range (out (index j))) := by
    simp [core,scalarWindowWork]
  have separate j k (hk : k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) :
      k ∉ Set.range (a j) ∧ k ∉ Set.range fan := by
    have h := common k hk
    exact ⟨fun ha => h.2 j (List.mem_append_left _ ((mem j k).2 ⟨h.1,Or.inl ha⟩)),h.1⟩
  choose code run using fun j => install j intervals (a j) (b j) ports base fixed out returned fan (localFan j) aux slots entry
    (owners j) (privateCtr j) (distinct j) covers (layout j)
    (fun k => separate j _ (Or.inl ⟨k,rfl⟩)) (fun k => separate j _ (Or.inr (Or.inl ⟨k,rfl⟩)))
    (fun k => separate j _ (Or.inr (Or.inr ⟨k,rfl⟩)))
    (fun k hk => ((mem j _).1 (baseIn j k hk)).1) (fun k => ((mem j _).1 (outIn j k)).1)
    (fun k hk => (common _ (Or.inr (Or.inr ⟨k,rfl⟩))).2 j (List.mem_append_left _ hk))
    (cap j).1 (cap j).2.1 (cap j).2.2
  refine ⟨(List.finRange Copy.lifecycles.length).foldr (fun j tail => (code j).seq tail) (.act .done),?_⟩
  intro host setup swaps table rate large p blocks pos rows label wide D R smaller W M inst archive X loadRate price
    x u S parent compact fresh written ready basis tmp
  apply copyPhaseRun stage phase host fan code work price p rate p.stageCells (by omega) (base ∘ index)
    (out ∘ index) fixed returned aux slots parent _ apart (fun j k hk => List.mem_append_left _ (baseIn j k hk))
    (fun j k => List.mem_append_left _ (outIn j k)) common x u S compact ready
  · intro j data v E live same tmpEq stock row
    obtain ⟨z,F,n,y,exec,user,paid,done,effect⟩ := run j host setup swaps table rate large p blocks pos rows label wide D R smaller S data v E (parent j)
      (fresh j) same live (written j) row (basis j).1 (basis j).2 (tmpEq.trans tmp) stock
    refine ⟨z,F,n,y,exec,user,?_,done,effect⟩
    intro js nd
    have charge := paid js nd
    let V := M^16*W
    have cells : V = p.cells := p.stageCells
    change _ ≤ _ + (_+_*p.cells+13*(76*(_+2)*V*142088+12)+142081*(rate*p.cells+14*V+19)+1+
      (core j).length*(rate*p.cells)+1+10*V.size+34) at charge
    rw [cells] at charge
    exact charge.trans (Nat.add_le_add_left (copyWindowBill _ _ _ _ _ _
      (by have := p.remainderSetup_le 1; omega)) _)
  · intro j k hk
    rcases List.mem_append.mp hk with h | h
    · exact ((mem j k).1 h).1
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (privateCtr j i).1

end IntegerMultBounds.MathlibTM2.M6.BitNode
