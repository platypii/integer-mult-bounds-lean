module

public import IntegerMultBounds.MathlibTM2.M6.BitCopyWriterLayout
public import IntegerMultBounds.MathlibTM2.M6.BitParentControlSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout M8.Machine.Segments
open Shared50ModularControl (prime)

local notation "B" => rowSwapBlock.tapes+35

/-- Read-only parent controls and the seven external tapes used to initialize a phase. -/
structure StagePhaseControls {T Z : ℕ} (p : CutoffNodeInput) (r : Fin 38 ↪ Fin T)
    (fields : Fin 6 → Fin T) (cut : Fin T) (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (parent : Fin T ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (S : Stacks Z prime) : Prop where
  controls : MoveControls p r fields cut count tmp buf (embStk parent S)
  modulus : S.R (external 0) = binSyms (prime^(p.w+1)).size (prime^(p.w+1))
  spectator : S.R (external 1) = binSyms p.stageWidth.size p.stageWidth
  unit : S.R (external 2) = binSyms 1 1
  atom : S.R (external 3) = binSyms (p.w+1).size (p.w+1)
  temp : S.R (external 4) = []
  saved : S.R (external 5) = []
  cutoff : S.R (external 6) = binSyms p.root.width.size p.cutoff

theorem StagePhaseControls.restore {T Z p r fields cut count tmp buf parent external}
    {S F : Stacks Z prime} (h : StagePhaseControls (T := T) p r fields cut count tmp buf parent external S)
    (parentKept : ∀ j, F.L (parent j) = S.L (parent j) ∧ F.R (parent j) = S.R (parent j))
    (externalKept : ∀ j, F.R (external j) = S.R (external j)) :
    StagePhaseControls p r fields cut count tmp buf parent external F :=
  ⟨h.controls.restore (fun j _ => parentKept j), (externalKept 0).trans h.modulus,
    (externalKept 1).trans h.spectator, (externalKept 2).trans h.unit, (externalKept 3).trans h.atom,
    (externalKept 4).trans h.temp, (externalKept 5).trans h.saved, (externalKept 6).trans h.cutoff⟩

/-- A single record image initializes every MOVE or COPY worker. Outside the record bank,
only the eight parent control words have nonempty stacks. -/
theorem windowWorkerSeed {T N n : ℕ} (p : CutoffNodeInput)
    (r : Fin 38 ↪ Fin (T+N)) (fields : Fin 6 → Fin (T+N)) (cut : Fin (T+N))
    (count : Fin 9 ↪ Fin (T+N)) (tmp buf : Fin (T+N)) (source : Fin T) (bank : Fin n ↪ Fin (T+N))
    (parent : Stacks (T+N) prime) (parentReady : MoveControls p r fields cut count tmp buf parent) :
    let payload := source.castAdd N
    let reset := parentMoveReset r fields cut count tmp buf
    let header := parentMoveHeaders r fields cut
    reset.Nodup → payload ∉ reset → (∀ j, payload ≠ bank j) →
    (∀ k j, header j ≠ bank k) → (∀ (k : Fin N) j, header j ≠ k.natAdd T) →
    let H := (T+N)+10
    let place := Fin.castAddEmb 10 (n := T+N)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let W := p.stageWidth
    let record := binSyms (A := prime) p.root.width.size p.cutoff
    let X := moveRecordSeed p.w W record [] []
    let extra := fun i : Fin (B+H) => ∃ k, (place (header k)).natAdd B = i
    ∃ seed : Stacks (B+H) prime,
      (∀ k, seed.R ((place (header k)).natAdd B) = parent.R (header k)) ∧
      (∀ k, seed.L (ports k) = X.L k ∧ seed.R (ports k) = X.R k) ∧
      (∀ i, (∀ j, ports j ≠ i) → seed.L i = [] ∧ (¬extra i → seed.R i = [])) ∧
      RecordReady (b := prime) (w := p.w) (W := W) (d := 16) (scheduledRecordPorts ports)
        (prime^(p.w+1)).size W.size record SparseRoleCircuit.encode (fun _ => blank) (fun _ => blank) 0 0 (fun _ => 0) seed ∧
      (∀ k : Fin B, 35 ≤ k.val → seed.L (ports k) = [] ∧ seed.R (ports k) = []) ∧
      let S := embStk share seed
      MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = [] := by
  intro payload reset header resetND sourceOff payloadBank headers suffixOff H place ports owner share W record X extra
  let valid := fun S : Stacks H prime =>
    MoveControls p r fields cut count tmp buf (embStk place S) ∧
    (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
    (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
    ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
  have separate {n m : ℕ} (j : Fin n) (k : Fin m) : k.natAdd n ≠ j.castAdd m := by
    intro eq
    have e := congrArg Fin.val eq
    change n+k.val = j.val at e
    omega
  obtain ⟨baseSeed,baseReady,clock,offHeader⟩ := parentControlSeed p r fields cut count tmp buf resetND
    (parent.R (r 0)) parentReady.clock
  have headerEq k : baseSeed.R (header k) = parent.R (header k) := by
    fin_cases k
    · exact clock
    · exact baseReady.radix.trans parentReady.radix.symm
    · exact baseReady.middle.trans parentReady.middle.symm
    · exact baseReady.stop.trans parentReady.stop.symm
    · exact (baseReady.inherited 0 (by decide) (by decide)).trans (parentReady.inherited 0 (by decide) (by decide)).symm
    · exact (baseReady.inherited 1 (by decide) (by decide)).trans (parentReady.inherited 1 (by decide) (by decide)).symm
    · exact (baseReady.inherited 2 (by decide) (by decide)).trans (parentReady.inherited 2 (by decide) (by decide)).symm
    · exact (baseReady.inherited 5 (by decide) (by decide)).trans (parentReady.inherited 5 (by decide) (by decide)).symm
  let privateSeed : Stacks H prime :=
    ⟨baseSeed.inp,baseSeed.out,Fin.addCases baseSeed.L (fun _ => []),Fin.addCases baseSeed.R (fun _ => [])⟩
  have baseView : embStk place privateSeed = baseSeed := by
    apply Stacks.ext
    · rfl
    · rfl
    · funext i; simp [embStk,place,privateSeed]
    · funext i; simp [embStk,place,privateSeed]
  have controls : valid privateSeed := by
    refine ⟨baseView ▸ baseReady,?_,?_,fun j => by simp [privateSeed]⟩
    · intro k
      simpa only [privateSeed,place,Fin.castAddEmb_apply,Fin.addCases_left] using offHeader (bank k) (headers k)
    · intro k
      simpa only [privateSeed,place,Fin.castAddEmb_apply,Fin.addCases_left] using offHeader (k.natAdd T) (suffixOff k)
  let workerSeed : Stacks (B+H) prime :=
    ⟨privateSeed.inp,privateSeed.out,Fin.addCases X.L privateSeed.L,Fin.addCases X.R privateSeed.R⟩
  have old := moveRecordStacks (w := p.w) (W := W) record (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  have onRecord k : workerSeed.L (ports k) = X.L k ∧ workerSeed.R (ports k) = X.R k := by
    simp [workerSeed,ports]
  have stored := old.1.returnPayload (outBank := scheduledRecordPorts ports) (F := workerSeed)
    (output := fun _ => 0) (fun i _ => onRecord _) (fun z => by
      change _ = readAt blank (workerSeed.L (ports owner)) (workerSeed.R (ports owner)) _
      rw [(onRecord owner).1,(onRecord owner).2]
      exact (old.1.src z).symm)
  have free k (hk : 35 ≤ k.val) := And.intro ((onRecord k).1.trans (old.2 k hk).1)
    ((onRecord k).2.trans (old.2 k hk).2)
  have agree k (ne : k ≠ place payload) :
      (embStk share workerSeed).L k = privateSeed.L k ∧ (embStk share workerSeed).R k = privateSeed.R k := by
    simp only [embStk,Function.comp_apply,share,Record.payloadBank_private _ _ _ ne,workerSeed,Fin.addCases_right]
    trivial
  have ctrl : valid (embStk share workerSeed) := by
    refine ⟨controls.1.restore (fun k hk => agree _ (place.injective.ne ?_)),?_,?_,?_⟩
    · rintro rfl
      change payload ∈ reset at hk
      exact sourceOff hk
    · intro j
      obtain ⟨l,r⟩ := agree _ (place.injective.ne (payloadBank j).symm)
      exact ⟨l.trans (controls.2.1 j).1,r.trans (controls.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := agree _ (place.injective.ne (separate source j))
      exact ⟨l.trans (controls.2.2.1 j).1,r.trans (controls.2.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := agree _ (separate payload j)
      exact ⟨l.trans (controls.2.2.2 j).1,r.trans (controls.2.2.2 j).2⟩
  have unused (i : Fin (B+H)) (away : ∀ j, ports j ≠ i) :
      workerSeed.L i = [] ∧ (¬extra i → workerSeed.R i = []) := by
    revert away
    refine Fin.addCases (fun j away => (away j rfl).elim) (fun k _ => ?_) i
    simp only [workerSeed,Fin.addCases_right]
    refine Fin.addCases (fun l => ?_) (fun h => by simp [privateSeed]) k
    have left : baseSeed.L l = [] := by
      by_cases mem : ∃ j, header j = l
      · obtain ⟨j,rfl⟩ := mem
        exact baseReady.left j
      · exact (offHeader l (fun j e => mem ⟨j,e⟩)).1
    refine ⟨by simpa [privateSeed] using left,fun miss => ?_⟩
    simpa [privateSeed] using (offHeader l (fun j eq => miss ⟨j,congrArg (fun a => (place a).natAdd B) eq⟩)).2
  refine ⟨workerSeed,?_,onRecord,unused,stored,free,ctrl⟩
  intro k
  simpa only [workerSeed,privateSeed,place,Fin.castAddEmb_apply,Fin.addCases_left,Fin.addCases_right] using headerEq k

end IntegerMultBounds.MathlibTM2.M6.BitNode
