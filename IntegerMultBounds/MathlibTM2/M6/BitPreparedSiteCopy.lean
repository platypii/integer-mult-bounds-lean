module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteCopy
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledPhasePlacement

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Allocate a distinct pair of controls for each COPY window. The owners
remain in the original bank, and adjoining the pairs preserves disjointness
of the private work lists in every enclosing machine. -/
theorem placeCopyWindowCounters {T n : ℕ} (fan : Fin (142081+2) ↪ Fin T) :
    let bank := Fin.castAddEmb (n*2) (n := T)
    ∃ localFan : Fin n → Fin (142081+2) ↪ Fin (T+n*2),
    ∀ {G : ℕ} (outer : Fin (T+n*2) ↪ Fin G),
    let old := bank.trans outer
    let ctr := fun j => ((Fin.natAddEmb 142081 (m := 2)).trans (localFan j)).trans outer
    (∀ j (k : Fin 142081), outer (localFan j (k.castAdd 2)) = old (fan (k.castAdd 2))) ∧
    (∀ j k, ctr j k ∉ Set.range old) ∧
    (∀ j (tmp saved : Fin T), let src := fan ((1 : Fin 2).natAdd 142081)
      [src,tmp,saved].Nodup → [old src,ctr j 1,old tmp,old saved].Nodup) ∧
    ∀ core : Fin n → List (Fin G), (∀ j k, k ∈ core j → k ∈ Set.range old) →
      (∀ i j, i ≠ j → (core i).Disjoint (core j)) →
      ∀ i j, i ≠ j → (core i ++ (List.finRange 2).map (ctr i)).Disjoint
        (core j ++ (List.finRange 2).map (ctr j)) := by
  intro bank
  let pair (j : Fin n) : Fin 2 ↪ Fin (n*2) :=
    ⟨fun k => finProdFinEquiv (j,k),fun _ _ eq => congrArg Prod.snd (finProdFinEquiv.injective eq)⟩
  let owners := (Fin.castAddEmb 2 (n := 142081)).trans fan
  let localFan (j : Fin n) := (finSumFinEquiv.symm.toEmbedding.trans (owners.sumMap (pair j))).trans
    finSumFinEquiv.toEmbedding
  refine ⟨localFan,?_⟩
  intro G outer old ctr
  have atOwner j (k : Fin 142081) : outer (localFan j (k.castAdd 2)) = old (fan (k.castAdd 2)) := by
    simp [localFan,old,bank,owners]
    rw [@finSumFinEquiv_symm_apply_castAdd 142081 2 k]
    rfl
  have atCounter j k : ctr j k = outer ((pair j k).natAdd T) := by
    change outer (localFan j (k.natAdd 142081)) = _
    simp [localFan]
    rw [@finSumFinEquiv_symm_apply_natAdd 142081 2 k]
    rfl
  have away j k : ctr j k ∉ Set.range old := by
    rintro ⟨x,eq⟩
    rw [atCounter] at eq
    have h := congrArg Fin.val (outer.injective eq)
    change x.val = T+(pair j k).val at h
    omega
  refine ⟨atOwner,away,?_,?_⟩
  · intro j tmp saved src distinct
    have miss (k : Fin T) : ctr j 1 ≠ old k := fun eq => away j 1 ⟨k,eq.symm⟩
    simpa [List.nodup_cons,old.injective.eq_iff,miss,Ne.symm (miss src)] using distinct
  intro core inside apart i j ne k hi hj
  rcases List.mem_append.mp hi with a | a <;> rcases List.mem_append.mp hj with b | b
  · exact apart i j ne a b
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp b
    exact away j l (inside i _ a)
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp a
    exact away i l (inside j _ b)
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨h,_,eq⟩ := List.mem_map.mp b
    rw [atCounter,atCounter] at eq
    have same := (Fin.natAddEmb T).injective (outer.injective eq)
    exact ne (congrArg Prod.fst (finProdFinEquiv.injective same)).symm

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

noncomputable def installedCopyWindowPrice {T : ℕ} (stage : Fin 9) (phase : StageRun) 
    (core : CopyIndex → List (Fin T)) (basisRate : CopyIndex → ℕ)
    (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ) (rate : ℕ) (p : CutoffNodeInput) (D R : ℝ) :
    CopyIndex → ℕ :=
  let loadRate := 13*(75*142088+6)
  fun j : CopyIndex => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
      (scheduledChild prime p.node ((basisOccurrence (.inl j)).child stage phase))+
      (setup (.inl (stage,phase,.inl j)) (rate+loadRate+(basisRate j+78))+swaps (.inl (stage,phase,.inl j))*swapVolumeRate p.w+
        basisRate j+390+3*(rate+loadRate)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*142088+12)+
        142081*(rate+33)+(core j).length*rate+46)*p.cells

def CopyPhaseExecution {P U : Type} {T Q : ℕ} (stage : Fin 9) (phase : StageRun)
    (intervals : NodeIntervalSite → Pr P T Q prime U) (entry : P)
    (ports : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (base : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
    (out : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned fan : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T)
    (ctr : CopyIndex → Fin 2 ↪ Fin T) (core work : CopyIndex → List (Fin T)) (basisRate : CopyIndex → ℕ)
    (blankHeaders : Stacks T prime → Prop) (code : Pr P T Q prime U) : Prop :=
    ∀ (host : P → Pr P T Q prime U) (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ),
    ScheduledIntervalsRun host intervals entry ports base fixed out returned aux slots setup swaps →
    ∀ rate : ℕ, 600 ≤ rate →
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let archive := binSyms (A := prime) p.root.width.size p.cutoff
    let price := installedCopyWindowPrice stage phase core basisRate setup swaps rate p D R
    ∀ (x : Fin 142081 → Fin (M^16*W) → ZMod 2) (u : HS T Q prime U) (caller : Stacks T prime) (parent : CopyIndex → Stacks rowT prime),
    PhaseHeaderSource source cut p caller → 0 < W →
    blankHeaders caller →
    ScalarWindowReturn fan [] x 0 caller caller →
    (∀ j i, caller.L (ctr j i) = [] ∧ caller.R (ctr j i) = []) →
    (∀ j, SiteMoveReady (base ((.inl (stage,phase,.inl j)))) fixed (out ((.inl (stage,phase,.inl j)))) returned aux slots p rate caller (parent j)) →
    caller.L (aux 0) = [] →
    ∃ (z : HS T Q prime U) (F : Stacks T prime) (n : ℕ) (y : Fin 142081 → Fin (M^16*W) → ZMod 2), Exec host code (mk u caller) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound caller F n ((178*Copy.lifecycles.length*p.cells+Copy.lifecycles.length*(8*archive.length+6)+2)+((List.ofFn price).sum+1)) ∧
      ScalarWindowReturn fan ((List.finRange Copy.lifecycles.length).flatMap work) y 0 caller F ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y

/-- Run the nine installed COPY windows on one dispatch table, starting from
their prepared headers. Every window clears its own counters and workspace. -/
theorem installedCopyPhaseRun (stage : Fin 9) (phase : StageRun) :
    let index := fun j : CopyIndex => (Sum.inl (stage,phase,Sum.inl j) : NodeIntervalSite)
    let spec := fun j : CopyIndex => basisOccurrence (.inl j)
    ∃ (A B : CopyIndex → List (FlatCoordinateSchedule.Op 16)) (basisRate states : CopyIndex → ℕ),
    ∀ {L : ℕ} (src : Fin (142081+2) ↪ Fin L),
    let n := Copy.lifecycles.length
    ∃ locals : CopyIndex → Fin (142081+2) ↪ Fin (L+n*2),
    (∀ j (i : Fin 2), locals j (i.natAdd 142081) ∉ Set.range (Fin.castAddEmb (n*2))) ∧
    ∀ {P U : Type} {T Q : ℕ} (outer : Fin (L+n*2) ↪ Fin T) (intervals : NodeIntervalSite → Pr P T Q prime U)
      (enter : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin L)
      (leave : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin L)
      (regs : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin L)
      (rows : NodeIntervalSite → Fin rowT ↪ Fin L) (row : Fin rowT ↪ Fin L)
      (results : NodeIntervalSite → Fin (142081+2) ↪ Fin L) (result : Fin (142081+2) ↪ Fin L)
      (scratch : Fin 2 ↪ Fin L) (slots : List (Fin T)) (entry : P),
    let old := (Fin.castAddEmb (n*2)).trans outer
    let a := fun j => (enter j).trans old
    let b := fun j => (leave j).trans old
    let ports := fun i => (regs i).trans old
    let base := fun i => (rows i).trans old
    let fixed := row.trans old
    let out := fun i => (results i).trans old
    let returned := result.trans old
    let fan := src.trans old
    let localFan := fun j => (locals j).trans outer
    let aux := scratch.trans old
    let core := fun j => scalarWindowWork (a j) (b j) (ports (index j)) (base (index j)) (out (index j)) fan
    let ctr := fun j => (Fin.natAddEmb 142081 (m := 2)).trans (localFan j)
    let work := fun j => core j ++ (List.finRange 2).map (ctr j)
    (∀ k, k ∉ Set.range fixed → k ∉ Set.range returned → k ∈ slots) →
    (∀ j, SiteBasisLayout (A j) (B j) (a j) (b j) (ports (index j)) (base (index j)) (out (index j)) fan ((spec j).owner stage phase)) →
    (∀ i j, i ≠ j → (core i).Disjoint (core j)) →
    (∀ j k, k ≠ rowSource → base (index j) k ∈ core j) → (∀ j k, out (index j) k ∈ core j) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ j, k ∉ core j) →
    (∀ j, states j ≤ Q ∧ stateCount (FlatCoordinateCleanSchedule.program (A j)) ≤ Q ∧
      stateCount (FlatCoordinateCleanSchedule.program (B j)) ≤ Q) →
    ∀ (headers : PhaseHeaderLayout A B a b (ports ∘ index) (base ∘ index) (out ∘ index) fan)
      (source : Fin 6 ↪ Fin T) (cut : Fin T),
    (∀ (j : CopyIndex) (l : Fin (headers.H j)) (k : Fin 6), headers.bank j l ≠ source k) → (∀ (j : CopyIndex) (l : Fin (headers.H j)), headers.bank j l ≠ cut) →
    cut ≠ source 4 → cut ≠ source 5 →
    ∃ code : Pr P T Q prime U, CopyPhaseExecution stage phase intervals entry ports base fixed out returned fan aux slots source cut
      ctr core work basisRate headers.destinations.Blank code := by
  classical
  intro index spec
  choose A B basisRate states install using preparedSiteCopy stage phase
  refine ⟨A,B,basisRate,states,?_⟩
  intro L src n
  obtain ⟨locals,placed⟩ := placeCopyWindowCounters (n := n) src
  refine ⟨locals,(placed (Function.Embedding.refl _)).2.1,?_⟩
  intro P U T Q outer intervals enter leave regs rows row resultBanks result scratch slots entry old a b ports
    base fixed out returned fan localFan aux core ctr work covers layout apart baseIn outIn common cap
  obtain ⟨owners,counters,copyPorts,separateWork⟩ := placed outer
  have off {m : ℕ} (bank : Fin m ↪ Fin L) j i : ctr j i ∉ Set.range (bank.trans old) :=
    fun ⟨k,eq⟩ => counters j i ⟨bank k,eq⟩
  have mem j k : k ∈ core j ↔ k ∉ Set.range fan ∧ (k ∈ Set.range (a j) ∨ k ∈ Set.range (b j) ∨
      k ∈ Set.range (ports (index j)) ∨ k ∈ Set.range (base (index j)) ∨ k ∈ Set.range (out (index j))) := by
    simp [core,scalarWindowWork]
  have coreInside j k (h : k ∈ core j) : k ∈ Set.range old := by
    rcases ((mem j k).1 h).2 with ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩
    all_goals exact ⟨_,rfl⟩
  have shared k (hk : k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) :
      k ∉ Set.range fan ∧ ∀ j, k ∉ work j := by
    refine ⟨(common k hk).1,?_⟩
    intro j h
    rcases List.mem_append.mp h with used | used
    · exact (common k hk).2 j used
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      exact hk.elim (off row j i) (fun h => h.elim (off result j i) (off scratch j i))
  have separate j k (hk : k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) :
      k ∉ Set.range (a j) ∧ k ∉ Set.range fan := by
    have h := common k hk
    exact ⟨fun ha => h.2 j ((mem j k).2 ⟨h.1,Or.inl ha⟩),h.1⟩
  have scratchOff (k : Fin 2) : src ((1 : Fin 2).natAdd 142081) ≠ scratch k := fun eq =>
    (common _ (Or.inr (Or.inr ⟨k,rfl⟩))).1 ⟨_,congrArg old eq⟩
  have distinct : [src ((1 : Fin 2).natAdd 142081),scratch 0,scratch 1].Nodup := by
    simp [scratch.injective.eq_iff]
    exact ⟨scratchOff 0,scratchOff 1⟩
  choose code run using fun j => install j intervals (a j) (b j) ports base fixed out returned fan (localFan j) aux slots entry
    (owners j) (fun i => ⟨off src j i,off (enter j) j i,off (leave j) j i,off (regs (index j)) j i,
      off (rows (index j)) j i,off (resultBanks (index j)) j i,off row j i,off result j i,off scratch j i⟩)
    (copyPorts j _ _ distinct) covers (layout j)
    (fun k => separate j _ (Or.inl ⟨k,rfl⟩)) (fun k => separate j _ (Or.inr (Or.inl ⟨k,rfl⟩)))
    (fun k => separate j _ (Or.inr (Or.inr ⟨k,rfl⟩)))
    (fun k hk => ((mem j _).1 (baseIn j k hk)).1) (fun k => ((mem j _).1 (outIn j k)).1)
    (fun k => (common _ (Or.inr (Or.inr ⟨k,rfl⟩))).2 j)
    (cap j).1 (cap j).2.1 (cap j).2.2
  intro headers source cut away offCut tmpCut savedCut
  obtain ⟨writer,prepare⟩ := headers.writer (P := P) (U := U) (Q := Q) source cut away offCut tmpCut savedCut
  refine ⟨writer.seq ((List.finRange Copy.lifecycles.length).foldr (fun j tail => (code j).seq tail) (.act .done)),?_⟩
  intro host setup swaps table rate large p blocks pos rows label wide D R smaller W M archive price
    x u caller parent input posW empty compact blankCtr initial auxBlank
  obtain ⟨v,S,elapsed,write,writerUser,writerBill,written,basis,stockBound,rowEq,outEq,exterior⟩ :=
    prepare host p u caller input.cutoff posW input.modulus input.width input.unit input.atom input.scratch input.saved (fun j k hk => empty _ ⟨j,k,hk,rfl⟩)
  have held k (hk : k ∈ Set.range fan ∨ k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) :=
    exterior k (hk.elim (fun inside j used => ((mem j _).1 used).1 inside) (fun h => (common k h).2))
  have fanEq k := held (fan k) (Or.inl ⟨k,rfl⟩)
  obtain ⟨start,tmp,entryReady⟩ := preparedPhaseEntry (base := base ∘ index) (out := out ∘ index)
    large stockBound held rowEq outEq compact auxBlank initial
  have fresh j i := exterior (ctr j i) (fun l h => counters j i (coreInside l _ h))
  let order := List.finRange Copy.lifecycles.length
  suffices phaseRun : ∃ z F n y, Exec host (order.foldr (fun j tail => (code j).seq tail) (.act .done)) (mk v S) n (mk z F) ∧
      z.user = v.user ∧ CleanupBound S F n ((List.ofFn price).sum+1) ∧
      ScalarWindowReturn fan (order.flatMap work) y 0 S F ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y by
    obtain ⟨z,F,n,y,exec,user,paid,done,effect⟩ := phaseRun
    refine ⟨z,F,_,y,write.seq exec,user.trans writerUser,writerBill.seq paid,?_,effect⟩
    refine ⟨done.fanData,done.words,?_,done.empty,?_⟩
    · intro i
      simpa only [(fanEq _).1,(fanEq _).2] using done.counters i
    · intro k off unused
      have eq := exterior k (fun j hj => unused (List.mem_flatMap.mpr
        ⟨j,List.mem_finRange j,List.mem_append_left _ hj⟩))
      exact ⟨(done.frame k off unused).1.trans eq.1,(done.frame k off unused).2.trans eq.2⟩
  apply copyPhaseRun stage phase host fan code work price p rate p.stageCells (by omega) (base ∘ index)
    (out ∘ index) fixed returned aux slots parent _ (separateWork core coreInside apart) (fun j k hk => List.mem_append_left _ (baseIn j k hk))
    (fun j k => List.mem_append_left _ (outIn j k)) shared x v S start entryReady
  · intro j data v E live same tmpEq stock row
    obtain ⟨z,F,n,y,exec,user,paid,done,effect⟩ := run j host setup swaps table rate large p blocks pos rows label wide D R smaller S data v E (parent j)
      (fun i => ⟨(fresh j i).1.trans (blankCtr j i).1,(fresh j i).2.trans (blankCtr j i).2⟩) same live (written j) row (basis j).1 (basis j).2 (tmpEq.trans tmp) stock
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
      exact off src j i

end IntegerMultBounds.MathlibTM2.M6.BitNode
