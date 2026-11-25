module

public import IntegerMultBounds.MathlibTM2.M6.BitRowCopyFanout

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopySweep

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

-- The standalone single-window seed lemma can be restored from 6dce5a88.
/-- Run all selected COPY windows on one owner bank, with the sum of their actual charges. -/
theorem preparedRowCopySweep {P U : Type} {T Q : ℕ}
    (stage : Fin 9) (phase : StageRun)
    (table : P → Pr P ((rowSwapBlock.tapes+35)+T) Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin ((rowSwapBlock.tapes+35)+T))
    (src : Fin ((rowSwapBlock.tapes+35)+T)) (share : Fin T ↪ Fin ((rowSwapBlock.tapes+35)+T))
    (L : CopyIndex → ℕ) (embed : ∀ j, Fin ((rowSwapBlock.tapes+35)+T) ↪ Fin (L j))
    (owners : ∀ j, Fin (142081+2) ↪ Fin (L j))
    (A B : CopyIndex → List (FlatCoordinateSchedule.Op 16))
    (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin (L j))
    (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin (L j))
    (code : ∀ j, Pr P (L j+2) Q prime U)
    (shared : ∀ j, embed j src = owners j ((Fin.last 142080).castAdd 2))
    (sourcePort : src = ports 24)
    (privateBank : ∀ j k, k ≠ src → ∀ i, owners j i ≠ embed j k)
    (layout : ∀ j, CopyBasisSeedLayout (embed j) (owners j) (A j) (B j) (a j) (b j)) :
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (program : Pr R G Q prime U)
      (reverseBank : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin G)
      (forwardBank : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin G)
      (workerBank : CopyIndex → Fin ((rowSwapBlock.tapes+35)+T) ↪ Fin G),
    ∃ writeBasis : Pr Empty (G+7) Q prime U,
    (∀ p : CutoffNodeInput, ∃ written : Stacks G prime, PhaseSeedExec writeBasis fan Copy.lifecycles.length p written ∧
      (∀ j i, let X := basisHeaderStacks (A j) (p.w+1) p.stageWidth
        written.L (reverseBank j i) = X.L i ∧ written.R (reverseBank j i) = X.R i) ∧
      (∀ j i, let X := basisHeaderStacks (B j) (p.w+1) p.stageWidth
        written.L (forwardBank j i) = X.L i ∧ written.R (forwardBank j i) = X.R i) ∧
      (∀ j k, k.val ≠ 24 → let X := moveRecordSeed p.w p.stageWidth (binSyms (A := prime) p.root.width.size p.cutoff) [] []
        written.L (workerBank j (ports k)) = X.L k ∧ written.R (workerBank j (ports k)) = X.R k) ∧
      (∀ j k, k ≠ src → (∀ i, ports i ≠ k) → written.L (workerBank j k) = [] ∧ written.R (workerBank j k) = []) ∧
      (∀ k, (∀ i, fan i ≠ k) → (∀ j i, workerBank j (ports i) ≠ k) → (∀ j i, reverseBank j i ≠ k) →
        (∀ j i, forwardBank j i ≠ k) → written.L k = [] ∧ written.R k = [])) ∧
    (∀ j, workerBank j src = fan ((Fin.last 142080).castAdd 2)) ∧
    (∀ j k, k ≠ src → (∀ i, fan i ≠ workerBank j k) ∧
      ∀ m, m ≠ j → ∀ l, workerBank m l ≠ workerBank j k) ∧
    ∀ (p : CutoffNodeInput) (available : Stacks T prime → Prop) (price setup swaps rate basisRate : CopyIndex → ℕ),
    (∀ j, RowCopyFanoutEffect table (code j) ports src share (embed j) (owners j) (A j) (B j)
      (a j) (b j) stage phase j available p (price j) (setup j) (swaps j) (rate j) (basisRate j)) →
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    let helper := (Fin.last 142080).castAdd 2
    let bill := fun j : CopyIndex => price j+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      basisRate j*V+390+39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
    ∀ (worker : Stacks ((rowSwapBlock.tapes+35)+T) prime) record dest q initial,
    RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q initial worker →
    (∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → worker.L (ports k) = [] ∧ worker.R (ports k) = []) →
    available (embStk share worker) → ∀ ownersIn, ∃ prepared : Stacks G prime,
    embStk fan prepared = ownersIn ∧
    (∀ j i, let X := basisHeaderStacks (A j) (p.w+1) W
      prepared.L (reverseBank j i) = X.L i ∧ prepared.R (reverseBank j i) = X.R i) ∧
    (∀ j i, let X := basisHeaderStacks (B j) (p.w+1) W
      prepared.L (forwardBank j i) = X.L i ∧ prepared.R (forwardBank j i) = X.R i) ∧
    (∀ k, (∀ i, fan i ≠ k) → (∀ j i, workerBank j i ≠ k) →
      (∀ j i, reverseBank j i ≠ k) → (∀ j i, forwardBank j i ≠ k) →
      prepared.L k = [] ∧ prepared.R k = []) ∧
    (∀ j k, k ≠ src → prepared.L (workerBank j k) = worker.L k ∧ prepared.R (workerBank j k) = worker.R k) ∧ ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ k, (∀ i, fan i ≠ k) → S.L k = prepared.L k ∧ S.R k = prepared.R k) →
    cleanupWeight (S.L (fan helper)) (S.R (fan helper)) ≤ 2*V+4 →
    ∃ z F t y, Exec body program (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((List.ofFn bill).sum+1) ∧ HelperFan fan y F ∧
      cleanupWeight (F.L (fan helper)) (F.R (fan helper)) ≤ 2*V+4 ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y := by
  classical
  let ext := fun j : CopyIndex => Fin.castAddEmb 2 (n := L j)
  obtain ⟨G,fan,R,body,program,place,atOwner,cover,apart,sweep⟩ := sharedCompactCopyWindows stage phase
    (fun j => L j+2) (fun j => (owners j).trans (ext j)) (fun _ => P)
    (fun j i => embProg (ext j) id (embProg (embed j) id (table i))) code
  let workerBank := fun j => ((embed j).trans (ext j)).trans (place j)
  choose ra rb pa pb ab fa fb seed using layout
  let placed j := (ext j).trans (place j)
  have recordOff j (k : Fin (rowSwapBlock.tapes+35)) (ne : k.val ≠ 24) :=
    privateBank j (ports k) (fun eq => ne (congrArg Fin.val (ports.injective (eq.trans sourcePort))))
  have recordShared j (k : Fin (rowSwapBlock.tapes+35)) (eq : k.val = 24) :
      ∃ h, owners j h = embed j (ports k) := by
    refine ⟨_,(shared j).symm.trans ?_⟩
    exact congrArg (embed j) (sourcePort.trans (congrArg ports (Fin.ext eq.symm)))
  let regs := fun j => (ports.trans (embed j)).trans (ext j)
  let writer (j : CopyIndex) : WorkerBasisLayout (regs j) :=
    ⟨A j,B j,(ra j).trans (ext j),(rb j).trans (ext j),
      fun k i => (ext j).injective.ne (pa j _ i),fun k i => (ext j).injective.ne (pb j _ i),
      fun i k => (ext j).injective.ne (ab j i k)⟩
  have owned j : (writer j).OwnerTapes ((owners j).trans (ext j)) := by
    refine ⟨fun k ne i => (ext j).injective.ne (recordOff j k ne i),?_,
      fun k i => (ext j).injective.ne (fa j i k),fun k i => (ext j).injective.ne (fb j i k)⟩
    intro k eq
    obtain ⟨h,hit⟩ := recordShared j k eq
    exact ⟨h,congrArg (ext j) hit⟩
  obtain ⟨writeBasis,write⟩ := allocatedPhaseSeed (Q := Q) (U := U) (fun j => L j+2)
    (fun j => (ports.trans (embed j)).trans (ext j)) writer (fun j => (owners j).trans (ext j))
    owned fan place cover apart
  refine ⟨G,fan,R,body,program,(fun j => (ra j).trans (placed j)),(fun j => (rb j).trans (placed j)),workerBank,writeBasis,?_,?_,?_,?_⟩
  · intro p
    let seed := fun j => (writer j).seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff)
    let blankFan : Stacks (142081+2) prime := ⟨[],[],fun _ => [],fun _ => []⟩
    obtain ⟨written,_,localView,_⟩ := sweep seed blankFan
    have banks j := recordBasisStacks_banks (regs j) (writer j).reverseBank (writer j).forwardBank
      (writer j).reverseOff (writer j).forwardOff (writer j).separate
      (moveRecordSeed p.w p.stageWidth (binSyms p.root.width.size p.cutoff) [] [])
      (basisHeaderStacks (A j) (p.w+1) p.stageWidth) (basisHeaderStacks (B j) (p.w+1) p.stageWidth)
    refine ⟨written,write p written localView,?_,?_,?_,?_,?_⟩
    · intro j i
      obtain ⟨hl,hr⟩ := localView j _ ((owned j).reversePrivate i)
      exact ⟨hl.trans ((banks j).2.1 i).1,hr.trans ((banks j).2.1 i).2⟩
    · intro j i
      obtain ⟨hl,hr⟩ := localView j _ ((owned j).forwardPrivate i)
      exact ⟨hl.trans ((banks j).2.2 i).1,hr.trans ((banks j).2.2 i).2⟩
    · intro j k ne
      obtain ⟨hl,hr⟩ := localView j _ ((owned j).recordPrivate k ne)
      exact ⟨hl.trans ((banks j).1 k).1,hr.trans ((banks j).1 k).2⟩
    · intro j k ne away
      obtain ⟨hl,hr⟩ := localView j (ext j (embed j k)) (fun i => (ext j).injective.ne (privateBank j k ne i))
      have w i := (ext j).injective.ne ((embed j).injective.ne (away i))
      have a i := (ext j).injective.ne (pa j k i).symm
      have b i := (ext j).injective.ne (pb j k i).symm
      change ∀ i, regs j i ≠ ext j (embed j k) at w
      change ∀ i, (writer j).reverseBank i ≠ ext j (embed j k) at a
      change ∀ i, (writer j).forwardBank i ≠ ext j (embed j k) at b
      exact ⟨hl.trans (by simp [seed,WorkerBasisLayout.seed,recordBasisStacks,embExt_off _ _ w,embExt_off _ _ a,embExt_off _ _ b]),
        hr.trans (by simp [seed,WorkerBasisLayout.seed,recordBasisStacks,embExt_off _ _ w,embExt_off _ _ a,embExt_off _ _ b])⟩
    · intro k ownerOff recordOff reverseOff forwardOff
      obtain ⟨j,l,off,rfl⟩ := cover k ownerOff
      obtain ⟨hl,hr⟩ := localView j l off
      have hw i := fun eq => recordOff j i (congrArg (place j) eq)
      have ha i := fun eq => reverseOff j i (congrArg (place j) eq)
      have hb i := fun eq => forwardOff j i (congrArg (place j) eq)
      have w : ∀ i, regs j i ≠ l := hw
      have a : ∀ i, (writer j).reverseBank i ≠ l := ha
      have b : ∀ i, (writer j).forwardBank i ≠ l := hb
      exact ⟨hl.trans (by simp [seed,WorkerBasisLayout.seed,recordBasisStacks,embExt_off _ _ w,embExt_off _ _ a,embExt_off _ _ b]),
        hr.trans (by simp [seed,WorkerBasisLayout.seed,recordBasisStacks,embExt_off _ _ w,embExt_off _ _ a,embExt_off _ _ b])⟩
  · intro j
    exact (congrArg (fun k => place j (ext j k)) (shared j)).trans (atOwner j _)
  · intro j k ne
    obtain ⟨off,disjoint⟩ := apart j (ext j (embed j k))
      (fun i => (ext j).injective.ne (privateBank j k ne i))
    exact ⟨off,fun m hm l => disjoint m hm _⟩
  intro p available price setup swaps rate basisRate runs W M inst V helper bill worker record dest q initial stored clean controls ownersIn
  choose seeds view pre post empty hl hr using fun j => seed j (p.w+1) W worker
  obtain ⟨prepared,shared,privateView,windows⟩ := sweep seeds ownersIn
  have basis j := recordBasisStacks_banks (embed j) (ra j) (rb j) (pa j) (pb j) (ab j)
    worker (basisHeaderStacks (A j) (p.w+1) W) (basisHeaderStacks (B j) (p.w+1) W)
  have atPrivate j k (off : ∀ i, owners j i ≠ k) := privateView j (ext j k)
    (fun i => (ext j).injective.ne (off i))
  refine ⟨prepared,shared,?_,?_,?_,?_,windows (p.w+1) (M^112*p.B) p.stageFactor bill ?_⟩
  · intro j i
    obtain ⟨left,right⟩ := atPrivate j (ra j i) (fun h => fa j h i)
    exact ⟨left.trans ((congrFun (hl j) _).trans ((basis j).2.1 i).1),
      right.trans ((congrFun (hr j) _).trans ((basis j).2.1 i).2)⟩
  · intro j i
    obtain ⟨left,right⟩ := atPrivate j (rb j i) (fun h => fb j h i)
    exact ⟨left.trans ((congrFun (hl j) _).trans ((basis j).2.2 i).1),
      right.trans ((congrFun (hr j) _).trans ((basis j).2.2 i).2)⟩
  · intro k ownerOff workerOff reverseOff forwardOff
    obtain ⟨j,l,privateTape,rfl⟩ := cover k ownerOff
    obtain ⟨left,right⟩ := privateView j l privateTape
    apply And.intro (left.trans ?_) (right.trans ?_)
    all_goals
      revert workerOff reverseOff forwardOff
      refine Fin.addCases (fun i => ?_) (fun i _ _ _ => ?_) l
    · intro w a b
      have hw h := fun eq => w j h (congrArg (placed j) eq)
      have ha h := fun eq => a j h (congrArg (placed j) eq)
      have hb h := fun eq => b j h (congrArg (placed j) eq)
      exact (congrFun (hl j) i).trans (by simp [recordBasisStacks,embExt_off _ _ hw,embExt_off _ _ ha,embExt_off _ _ hb])
    · exact (empty j i).1
    · intro w a b
      have hw h := fun eq => w j h (congrArg (placed j) eq)
      have ha h := fun eq => a j h (congrArg (placed j) eq)
      have hb h := fun eq => b j h (congrArg (placed j) eq)
      exact (congrFun (hr j) i).trans (by simp [recordBasisStacks,embExt_off _ _ hw,embExt_off _ _ ha,embExt_off _ _ hb])
    · exact (empty j i).2
  · intro j k ne
    obtain ⟨hl,hr⟩ := privateView j (ext j (embed j k)) (fun i => (ext j).injective.ne (privateBank j k ne i))
    exact ⟨hl.trans (congrArg (fun E => Stacks.L E k) (view j)),hr.trans (congrArg (fun E => Stacks.R E k) (view j))⟩
  intro j x u S live frame compact
  obtain ⟨z,F,t,y,run,user,paid,out,stock,_,effect⟩ :=
    runs j record dest q initial x u S (seeds j) (empty j) (view j ▸ stored) (view j ▸ clean)
      (view j ▸ controls) (pre j) (post j) live frame compact
  exact ⟨z,F,t,y,run,user,paid,out,stock.le,effect⟩

/-- Copy the caller's eight words into each blank private row bank and charge the execution. -/
theorem installRowCopyHeaders {T H Q : ℕ} {P U : Type} (body : P → Pr P H Q prime U)
    (parent : Fin rowT ↪ Fin H) (base : Fin rowT ↪ Fin T) (bank : CopyIndex → Fin T ↪ Fin H)
    (copyTmp copySaved : Fin H) :
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
    let header := parentMoveHeaders r rowDirectory (rowRegisters 38)
    let slot := fun i : CopyIndex × Fin 8 => bank i.1 (base (header i.2))
    Function.Injective slot →
    (∀ i j, slot i ≠ parent (header j)) →
    (∀ i, [parent (header i.2),slot i,copyTmp,copySaved].Nodup) →
    (∀ j k i, slot i = bank j k → ∃ h, base (header h) = k) →
    ∃ code : Pr P H Q prime U, ∀ (p : CutoffNodeInput) u S,
      MoveControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk parent S) →
      (∀ j k, k ≠ base rowSource → S.L (bank j k) = [] ∧ S.R (bank j k) = []) → S.R copyTmp = [] → S.R copySaved = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (max 1 Copy.lifecycles.length*(300*p.cells)) ∧
        (∀ j, MoveControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer
          (embStk base (embStk (bank j) F))) ∧
        (∀ j k, k ≠ base rowSource → (∀ h, base (header h) ≠ k) → F.L (bank j k) = [] ∧ F.R (bank j k) = []) ∧
        (∀ j, F.R (bank j (base rowSource)) = S.R (bank j (base rowSource))) ∧
        F.L = S.L ∧ ∀ k, (∀ i, slot i ≠ k) → F.R k = S.R k := by
  intro r header slot inject apart regs privateSlot
  let target := Function.Embedding.mk slot inject
  obtain ⟨code,run⟩ := installWindowControlHeaders body parent r rowDirectory (rowRegisters 38)
    rowCounters rowTemp rowBuffer target copyTmp copySaved apart regs
  refine ⟨code,?_⟩
  intro p u S ready vacant tmp saved
  have sourceOff : rowSource ∉ parentMoveReset r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer := by decide
  have headerOff h : base (header h) ≠ base rowSource := by
    intro eq
    apply sourceOff
    rw [← base.injective eq]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨h,rfl⟩)
  obtain ⟨z,F,n,exec,user,paid,left,loaded,frame⟩ := run p u S ready
    (fun i => (vacant i.1 _ (headerOff i.2)).2) tmp saved
  have free j k (privateTape : k ≠ base rowSource) (off : ∀ h, base (header h) ≠ k) : F.L (bank j k) = [] ∧ F.R (bank j k) = [] := by
    refine ⟨(congrFun left _).trans (vacant j k privateTape).1,(frame _ ?_).trans (vacant j k privateTape).2⟩
    intro i eq
    obtain ⟨h,hit⟩ := privateSlot j k i eq
    exact off h hit
  have payload j := frame (bank j (base rowSource)) (fun i eq => by
    obtain ⟨h,hit⟩ := privateSlot j _ i eq
    exact headerOff h hit)
  refine ⟨z,F,n,exec,user,paid,?_,free,payload,left,frame⟩
  intro j
  apply ready.restore
  intro k mem
  rcases List.mem_append.mp mem with head | scratch
  · obtain ⟨h,rfl⟩ := List.mem_ofFn.mp head
    exact ⟨((congrFun left _).trans (vacant j _ (headerOff h)).1).trans (ready.left h).symm,loaded (j,h)⟩
  · have distinct : (parentMoveReset r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer).Nodup := by decide
    have ne : k ≠ rowSource := fun eq => sourceOff (eq ▸ List.mem_append_right _ scratch)
    have empty := free j (base k) (base.injective.ne ne) (fun h eq => (List.nodup_append.mp distinct).2.2 _ (List.mem_ofFn.mpr ⟨h,rfl⟩)
      _ scratch (base.injective eq))
    exact ⟨empty.1.trans (ready.scratch k scratch).1.symm,empty.2.trans (ready.scratch k scratch).2.symm⟩

private theorem extendRowSeed {n T : ℕ} (base : Fin n ↪ Fin T) (seed : Stacks n prime) :
    ∃ parent : Stacks T prime, embStk base parent = seed ∧
      ∀ k, k ∉ Set.range base → parent.L k = [] ∧ parent.R k = [] := by
  classical
  let parent : Stacks T prime :=
    ⟨seed.inp,seed.out,embExt base seed.L (fun _ => []),embExt base seed.R (fun _ => [])⟩
  have view : embStk base parent = seed := by
    apply Stacks.ext
    · rfl
    · rfl
    · funext k; exact embExt_apply base.injective seed.L (fun _ => []) k
    · funext k; exact embExt_apply base.injective seed.R (fun _ => []) k
  refine ⟨parent,view,?_⟩
  intro k off
  have away : ∀ j, base j ≠ k := fun j eq => off ⟨j,eq⟩
  exact ⟨embExt_off seed.L (fun _ => []) away,embExt_off seed.R (fun _ => []) away⟩

private theorem rowParentSeed {T : ℕ} (base : Fin rowT ↪ Fin T) (p : CutoffNodeInput) (clock : List (Fin (prime+4))) (len : clock.length = p.w) :
    ∃ parent : Stacks T prime,
      parent.R (base (rowRegisters 0)) = clock ∧
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base parent) ∧
      ∀ j, (∀ h, base (parentMoveHeaders ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) h) ≠ j) → parent.L j = [] ∧ parent.R j = [] := by
  classical
  let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
  obtain ⟨seed,seedReady,clockEq,offHeader⟩ := parentControlSeed p r rowDirectory (rowRegisters 38)
    rowCounters rowTemp rowBuffer (by decide) clock len
  obtain ⟨parent,view,empty⟩ := extendRowSeed base seed
  refine ⟨parent,(congrArg (fun E => Stacks.R E (rowRegisters 0)) view).trans clockEq,?_⟩
  refine ⟨view ▸ seedReady,?_⟩
  intro k off
  by_cases mem : k ∈ Set.range base
  · obtain ⟨l,rfl⟩ := mem
    have free := offHeader l (fun j eq => off j (congrArg base eq))
    change (embStk base parent).L l = [] ∧ (embStk base parent).R l = []
    rw [view]
    exact free
  · exact empty k mem

/-- Compile the selected COPY sweep once for all wide nodes of the framed host. -/
theorem scheduledRowCopySweep :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun),
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (program : Pr R G Q prime U) (A B : CopyIndex → List (FlatCoordinateSchedule.Op 16))
      (reverseBank : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin G)
      (forwardBank : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin G)
      (bank : CopyIndex → Fin T ↪ Fin G)
      (recordBank : CopyIndex → Fin (rowSwapBlock.tapes+35) ↪ Fin G) (setup swaps rate basisRate : CopyIndex → ℕ),
    ∃ writeBasis : Pr Empty (G+7) Q prime U,
    (∀ p : CutoffNodeInput, ∃ written : Stacks G prime, PhaseSeedExec writeBasis fan Copy.lifecycles.length p written ∧
      (∀ j i, let X := basisHeaderStacks (A j) (p.w+1) p.stageWidth
        written.L (reverseBank j i) = X.L i ∧ written.R (reverseBank j i) = X.R i) ∧
      (∀ j i, let X := basisHeaderStacks (B j) (p.w+1) p.stageWidth
        written.L (forwardBank j i) = X.L i ∧ written.R (forwardBank j i) = X.R i) ∧
      (∀ j k, k.val ≠ 24 → let X := moveRecordSeed p.w p.stageWidth (binSyms (A := prime) p.root.width.size p.cutoff) [] []
        written.L (recordBank j k) = X.L k ∧ written.R (recordBank j k) = X.R k) ∧
      (∀ j k, k ≠ base rowSource → written.L (bank j k) = [] ∧ written.R (bank j k) = []) ∧
      (∀ k, (∀ i, fan i ≠ k) → (∀ j i, recordBank j i ≠ k) → (∀ j i, reverseBank j i ≠ k) →
        (∀ j i, forwardBank j i ≠ k) → written.L k = [] ∧ written.R k = [])) ∧
    let header := parentMoveHeaders ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38)
    let slot := fun i : CopyIndex × Fin 8 => bank i.1 (base (header i.2))
    (∀ j, recordBank j 24 = fan ((Fin.last 142080).castAdd 2)) ∧
    Function.Injective slot ∧ (∀ i k, fan k ≠ slot i) ∧
    (∀ j k i, slot i = bank j k → ∃ h, base (header h) = k) ∧
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let price := fun j : CopyIndex => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ((basisOccurrence (.inl j)).child stage phase))+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    let helper := (Fin.last 142080).castAdd 2
    let bill := fun j : CopyIndex => price j+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      basisRate j*V+390+39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
    ∀ caller : Stacks rowT prime, MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
      rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer caller → ∀ ownersIn, ∃ prepared : Stacks G prime,
    let record := moveRecordSeed p.w W (binSyms (A := prime) p.root.width.size p.cutoff) [] []
    embStk fan prepared = ownersIn ∧
    (∀ j i, let X := basisHeaderStacks (A j) (p.w+1) W
      prepared.L (reverseBank j i) = X.L i ∧ prepared.R (reverseBank j i) = X.R i) ∧
    (∀ j i, let X := basisHeaderStacks (B j) (p.w+1) W
      prepared.L (forwardBank j i) = X.L i ∧ prepared.R (forwardBank j i) = X.R i) ∧
    (∀ k, (∀ i, fan i ≠ k) → (∀ i, slot i ≠ k) → (∀ j i, recordBank j i ≠ k) →
      (∀ j i, reverseBank j i ≠ k) → (∀ j i, forwardBank j i ≠ k) →
      prepared.L k = [] ∧ prepared.R k = []) ∧
    (∀ j k, k.val ≠ 24 → prepared.L (recordBank j k) = record.L k ∧ prepared.R (recordBank j k) = record.R k) ∧
    (∀ j h, prepared.L (slot (j,h)) = [] ∧ prepared.R (slot (j,h)) = caller.R (header h)) ∧ ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ k, (∀ i, fan i ≠ k) → S.L k = prepared.L k ∧ S.R k = prepared.R k) →
    cleanupWeight (S.L (fan helper)) (S.R (fan helper)) ≤ 2*V+4 →
    ∃ z F t y, Exec body program (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((List.ofFn bill).sum+1) ∧ HelperFan fan y F ∧
      cleanupWeight (F.L (fan helper)) (F.R (fan helper)) ≤ 2*V+4 ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y := by
  classical
  obtain ⟨need,make⟩ := scheduledRowCopyFanout
  refine ⟨need,?_⟩
  intro P U T Q room host base out apart archive baseOff outOff entry framed chain stage phase
  let N := rowSwapBlock.tapes+35
  let ports := Fin.castAddEmb T (n := N)
  let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
  let src := (scheduledRecordPorts ports) 24
  let table := fun l => embProg share id (host l)
  choose A B L embed owners a b shared privateBank layout compile using
    make room host base out apart archive baseOff outOff entry framed chain stage phase
  choose code setup swaps rate basisRate execute using compile
  obtain ⟨G,fan,R,body,program,reverseBank,forwardBank,workerBank,writeBasis,write,atSource,privateSlot,sweep⟩ := preparedRowCopySweep stage phase table ports src share L
    embed owners A B a b code shared rfl privateBank layout
  let bank := fun j => share.trans (workerBank j)
  refine ⟨G,fan,R,body,program,A,B,reverseBank,forwardBank,bank,(fun j => ports.trans (workerBank j)),setup,swaps,rate,basisRate,writeBasis,?_,?_⟩
  · intro p
    obtain ⟨written,exec,rev,fwd,record,free,unused⟩ := write p
    refine ⟨written,exec,rev,fwd,record,?_,unused⟩
    intro j k ne
    have separate (i : Fin N) : ports i ≠ k.natAdd N := by
      intro eq
      have e := congrArg Fin.val eq
      change i.val = N+k.val at e
      omega
    have atTape := Record.payloadBank_private ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource) k ne
    apply free j (share k)
    · rw [atTape]
      exact (separate 24).symm
    · rw [atTape]
      exact separate
  intro header slot
  have distinct : Function.Injective header := List.nodup_ofFn.mp (by decide : (List.ofFn header).Nodup)
  have off h : share (base (header h)) ≠ src := by
    have ne : base (header h) ≠ base rowSource := base.injective.ne ((by decide : ∀ i, header i ≠ rowSource) h)
    rw [show share (base (header h)) = (base (header h)).natAdd N from Record.payloadBank_private _ _ _ ne]
    intro eq
    have e := congrArg Fin.val eq
    change rowSwapBlock.tapes+35+_ = 24 at e
    omega
  have separate j h := privateSlot j _ (off h)
  refine ⟨atSource,?_,fun i => (separate i.1 i.2).1,?_,?_⟩
  · rintro ⟨j,h⟩ ⟨m,l⟩ eq
    by_cases same : j = m
    · subst m
      exact congrArg (Prod.mk j) (distinct (base.injective ((bank j).injective eq)))
    · exact ((separate m l).2 j same _ eq).elim
  · rintro j k ⟨m,h⟩ eq
    by_cases same : j = m
    · subst m
      exact ⟨h,(bank j).injective eq⟩
    · exact ((separate m h).2 j same _ eq.symm).elim
  intro p blocks pos rows before wide D R smaller price W M inst V helper bill
  let available := fun S : Stacks T prime =>
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) ∧
      ∀ j, j ∉ Set.range (rowSmall.trans base) → S.L j = [] ∧ S.R j = []
  intro caller callerReady ownersIn
  obtain ⟨parent,clockEq,ready⟩ := rowParentSeed base p (caller.R (rowRegisters 0)) callerReady.clock
  let record := binSyms (A := prime) p.root.width.size p.cutoff
  let X := moveRecordSeed p.w W record [] []
  let worker : Stacks (N+T) prime :=
    ⟨parent.inp,parent.out,Fin.addCases X.L parent.L,Fin.addCases X.R parent.R⟩
  let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
  have onRecord k : worker.L (ports k) = X.L k ∧ worker.R (ports k) = X.R k := by
    simp [worker,ports]
  have old := moveRecordStacks (w := p.w) (W := W) record (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  have stored := old.1.returnPayload (outBank := scheduledRecordPorts ports) (F := worker)
    (output := fun _ => 0) (fun _ _ => onRecord _) (fun z => by
      change _ = readAt blank (worker.L (ports owner)) (worker.R (ports owner)) _
      rw [(onRecord owner).1,(onRecord owner).2]
      exact (old.1.src z).symm)
  have agree k (ne : k ≠ base rowSource) :
      (embStk share worker).L k = parent.L k ∧ (embStk share worker).R k = parent.R k := by
    simp [embStk,share,Record.payloadBank_private _ _ _ ne,worker]
  have ctrl : available (embStk share worker) := by
    constructor
    · apply ready.1.restore
      intro k mem
      apply agree _ (base.injective.ne ?_)
      rintro rfl
      exact (by decide : rowSource ∉ parentMoveReset
        ((Fin.castLEEmb (Nat.le_succ 38)).trans rowRegisters) rowDirectory
        (rowRegisters 38) rowCounters rowTemp rowBuffer) mem
    · intro k off
      obtain ⟨hl,hr⟩ := agree k (fun eq => off ⟨56,eq.symm⟩)
      have free := ready.2 k (fun h eq => by
        apply off
        subst k
        fin_cases h <;> exact ⟨_,rfl⟩)
      exact ⟨hl.trans free.1,hr.trans free.2⟩
  obtain ⟨prepared,shared,reverseContents,forwardContents,unused,contents,run⟩ := sweep p available price setup swaps rate basisRate
    (fun j => execute j p blocks pos rows before wide D R smaller) worker record
    (fun _ => blank) 0 (fun _ => 0) stored (fun k hk =>
      ⟨(onRecord k).1.trans (old.2 k hk).1,(onRecord k).2.trans (old.2 k hk).2⟩) ctrl ownersIn
  refine ⟨prepared,shared,reverseContents,forwardContents,?_,?_,fun j h => ?_,run⟩
  · intro k ownerOff headerOff recordOff reverseOff forwardOff
    by_cases hit : ∃ j i, workerBank j i = k
    · obtain ⟨j,i,rfl⟩ := hit
      revert ownerOff headerOff recordOff
      refine Fin.addCases (fun l _ _ recOff => (recOff j l rfl).elim) (fun l _ hdrOff _ => ?_) i
      have ne : l.natAdd N ≠ src := by
        intro eq
        have h := congrArg Fin.val eq
        change rowSwapBlock.tapes+35+_ = 24 at h
        omega
      obtain ⟨hl,hr⟩ := contents j _ ne
      have free := ready.2 l (fun h eq => hdrOff (j,h) (by
        change workerBank j (share (base (header h))) = _
        rw [show share (base (header h)) = (base (header h)).natAdd N from Record.payloadBank_private _ _ _
          (base.injective.ne ((by decide : ∀ i, header i ≠ rowSource) h)),eq]))
      exact ⟨hl.trans (by simpa [worker] using free.1),hr.trans (by simpa [worker] using free.2)⟩
    · exact unused k ownerOff (fun j i eq => hit ⟨j,i,eq⟩) reverseOff forwardOff
  · intro j k ne
    obtain ⟨hl,hr⟩ := contents j (ports k) (fun eq => ne (congrArg Fin.val eq))
    exact ⟨hl.trans (onRecord k).1,hr.trans (onRecord k).2⟩
  have ne : header h ≠ rowSource := (by decide : ∀ i, header i ≠ rowSource) h
  refine ⟨(contents j _ (off h)).1.trans ((agree _ (base.injective.ne ne)).1.trans (ready.1.left h)),?_⟩
  apply (contents j _ (off h)).2.trans
  apply (agree _ (base.injective.ne ne)).2.trans
  fin_cases h
  · exact clockEq
  · exact ready.1.radix.trans callerReady.radix.symm
  · exact ready.1.middle.trans callerReady.middle.symm
  · exact ready.1.stop.trans callerReady.stop.symm
  · exact (ready.1.inherited 0 (by decide) (by decide)).trans (callerReady.inherited 0 (by decide) (by decide)).symm
  · exact (ready.1.inherited 1 (by decide) (by decide)).trans (callerReady.inherited 1 (by decide) (by decide)).symm
  · exact (ready.1.inherited 2 (by decide) (by decide)).trans (callerReady.inherited 2 (by decide) (by decide)).symm
  · exact (ready.1.inherited 5 (by decide) (by decide)).trans (callerReady.inherited 5 (by decide) (by decide)).symm

private theorem writerCompatible {G H K N : ℕ} {J I : Type} {A B : J → ℕ}
    (fan : Fin K → Fin G) (helper : Fin K) (target : I → Fin G)
    (recordBank : J → Fin N → Fin G) (payload : Fin N)
    (rev : ∀ j, Fin (A j) → Fin G) (fwd : ∀ j, Fin (B j) → Fin G)
    (image prepared : Stacks G H) (record : Stacks N H)
    (X : ∀ j, Stacks (A j) H) (Y : ∀ j, Stacks (B j) H)
    (atSource : ∀ j, recordBank j payload = fan helper)
    (blankTarget : ∀ i, image.L (target i) = [] ∧ image.R (target i) = [])
    (ph : ∀ i, prepared.L (target i) = [])
    (wrec : ∀ j i, i.val ≠ payload.val → image.L (recordBank j i) = record.L i ∧ image.R (recordBank j i) = record.R i)
    (prec : ∀ j i, i.val ≠ payload.val → prepared.L (recordBank j i) = record.L i ∧ prepared.R (recordBank j i) = record.R i)
    (wr : ∀ j i, image.L (rev j i) = (X j).L i ∧ image.R (rev j i) = (X j).R i)
    (pr : ∀ j i, prepared.L (rev j i) = (X j).L i ∧ prepared.R (rev j i) = (X j).R i)
    (wf : ∀ j i, image.L (fwd j i) = (Y j).L i ∧ image.R (fwd j i) = (Y j).R i)
    (pf : ∀ j i, prepared.L (fwd j i) = (Y j).L i ∧ prepared.R (fwd j i) = (Y j).R i)
    (wfree : ∀ k, (∀ i, fan i ≠ k) → (∀ j i, recordBank j i ≠ k) → (∀ j i, rev j i ≠ k) → (∀ j i, fwd j i ≠ k) → image.L k = [] ∧ image.R k = [])
    (pfree : ∀ k, (∀ i, fan i ≠ k) → (∀ i, target i ≠ k) → (∀ j i, recordBank j i ≠ k) → (∀ j i, rev j i ≠ k) → (∀ j i, fwd j i ≠ k) → prepared.L k = [] ∧ prepared.R k = [])
    (k : Fin G) (off : ∀ h, fan h ≠ k) : image.L k = prepared.L k ∧
      ((∀ i, target i ≠ k) → image.R k = prepared.R k) := by
  classical
  by_cases hit : ∃ i, target i = k
  · obtain ⟨i,rfl⟩ := hit
    exact ⟨(blankTarget i).1.trans (ph i).symm,fun miss => (miss i rfl).elim⟩
  have noTarget := fun i eq => hit ⟨i,eq⟩
  suffices image.L k = prepared.L k ∧ image.R k = prepared.R k from ⟨this.1,fun _ => this.2⟩
  by_cases hitRecord : ∃ j i, recordBank j i = k
  · obtain ⟨j,i,rfl⟩ := hitRecord
    have ne : i.val ≠ payload.val := fun eq => off _ ((atSource j).symm.trans (congrArg (recordBank j) (Fin.ext eq.symm)))
    exact ⟨(wrec j i ne).1.trans (prec j i ne).1.symm,(wrec j i ne).2.trans (prec j i ne).2.symm⟩
  by_cases reverse : ∃ j i, rev j i = k
  · obtain ⟨j,i,rfl⟩ := reverse
    exact ⟨(wr j i).1.trans (pr j i).1.symm,(wr j i).2.trans (pr j i).2.symm⟩
  by_cases forward : ∃ j i, fwd j i = k
  · obtain ⟨j,i,rfl⟩ := forward
    exact ⟨(wf j i).1.trans (pf j i).1.symm,(wf j i).2.trans (pf j i).2.symm⟩
  have nr := fun j i eq => hitRecord ⟨j,i,eq⟩
  have na := fun j i eq => reverse ⟨j,i,eq⟩
  have nb := fun j i eq => forward ⟨j,i,eq⟩
  have w := wfree k off nr na nb
  have f := pfree k off noTarget nr na nb
  exact ⟨w.1.trans f.1.symm,w.2.trans f.2.symm⟩

/-- Initialize and execute all nine framed COPY windows on the caller’s arena. -/
theorem initializedRowCopySweep :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun),
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (setup swaps rate basisRate : CopyIndex → ℕ),
    ∀ {Z : ℕ} (outer : Fin (G+7) ↪ Fin Z) (parent : Fin rowT ↪ Fin Z),
    let arena := (Fin.castAddEmb 7).trans outer
    let ext := (Fin.natAddEmb G).trans outer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
    let header := parentMoveHeaders r rowDirectory (rowRegisters 38)
    (∀ l j, arena l ≠ parent j) →
    (∀ j h, [parent (header h),arena j,ext 4,ext 5].Nodup) →
    let machine := fun i => embProg arena id (body i)
    ∃ sweepCode : Pr R Z Q prime U,
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let childCost := fun j : CopyIndex => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ((basisOccurrence (.inl j)).child stage phase))
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    let helper := (Fin.last 142080).castAdd 2
    let overhead := fun j : CopyIndex => (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      basisRate j*V+390+39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
    ∀ x u S stockLimit, (∀ i : Fin 142081, let k := arena (fan (i.castAdd 2))
      cleanupWeight (S.L k) (S.R k) ≤ stockLimit) → S.L (ext 4) = [] →
    StagePhaseControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent ext S →
    (∀ l, (∀ h, fan h ≠ l) → S.L (arena l) = [] ∧ S.R (arena l) = []) →
    HelperFan (fan.trans arena) x S →
    cleanupWeight (S.L (arena (fan helper))) (S.R (arena (fan helper))) ≤ 2*V+4 →
    ∃ z F n y, Exec machine sweepCode (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (((178*9*p.cells+9*(8*p.root.width.size+6)+2)+2700*p.cells)+((List.ofFn overhead).sum+1)+4*G+1+142081*(stockLimit+14*V+19)+1+(List.ofFn childCost).sum) ∧
      HelperFan (fan.trans arena) y F ∧
      (∀ i : Fin 142081, let k := arena (fan (i.castAdd 2))
        F.L k = [] ∧ F.R k = List.ofFn (fun j => SparseRoleCircuit.encode (y i j))) ∧
      (∀ k, (∀ h, arena (fan h) ≠ k) → F.L k = S.L k ∧ F.R k = S.R k) ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y := by
  classical
  obtain ⟨need,make⟩ := scheduledRowCopySweep
  refine ⟨need,?_⟩
  intro P U T Q room host base out apart archive baseOff outOff entry framed chain stage phase
  obtain ⟨G,fan,R,body,program,A,B,rev,fwd,bank,recordBank,setup,swaps,rate,basisRate,
    writer,write,atSource,inject,privateSlot,_,sweep⟩ :=
    make room host base out apart archive baseOff outOff entry framed chain stage phase
  refine ⟨G,fan,R,body,setup,swaps,rate,basisRate,?_⟩
  intro Z outer parent arena ext r header separate regs machine
  let target : CopyIndex × Fin 8 ↪ Fin G := ⟨_,inject⟩
  obtain ⟨loader,load⟩ := initializeWindowBanks machine outer parent writer fan r rowDirectory
    (rowRegisters 38) rowCounters rowTemp rowBuffer target privateSlot separate (fun i => regs _ _)
  obtain ⟨release,clear⟩ := releaseWindowBank machine arena fan
  let full := fan.trans arena
  let pack := (List.finRange 142081).foldr (fun i tail =>
    (compactOwner (full (i.castAdd 2)) (ext 4) (ext 5)).seq tail) (.act .done : Pr R Z Q prime U)
  refine ⟨((loader.seq (embProg arena id program)).seq release).seq pack,?_⟩
  intro p blocks pos rows before wide D R smaller childCost W M inst V helper overhead x u S stockLimit ownerStock tmpLeft controls vacant live compact
  let price := fun j : CopyIndex => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ((basisOccurrence (.inl j)).child stage phase))+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
  let bill := fun j : CopyIndex => price j+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      basisRate j*V+390+39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
  obtain ⟨image,init,wr,wf,wrec,wbank,wfree⟩ := write p
  obtain ⟨prepared,_,pr,pf,pfree,prec,ph,run⟩ := sweep p blocks pos rows before wide D R smaller
    (embStk parent S) controls.controls (embStk (fan.trans arena) S)
  have blankTarget (i : CopyIndex × Fin 8) := wbank i.1 (base (header i.2))
    (base.injective.ne ((by decide : ∀ h, header h ≠ rowSource) i.2))
  have compat := writerCompatible fan helper target (fun j => recordBank j) 24 (fun j => rev j) (fun j => fwd j)
    image prepared (moveRecordSeed p.w W (binSyms p.root.width.size p.cutoff) [] [])
    (fun j => basisHeaderStacks (A j) (p.w+1) W) (fun j => basisHeaderStacks (B j) (p.w+1) W) atSource blankTarget (fun i => (ph i.1 i.2).1) wrec prec wr pr wf pf wfree pfree
  obtain ⟨v,E,m,start,user,paid,loaded,held⟩ := load p image prepared init compat (fun i => (blankTarget i).2)
    u S controls.controls (fun i => (ph i.1 i.2).2) controls.modulus controls.spectator controls.unit controls.atom
    controls.temp controls.saved controls.cutoff vacant
  have kept h := held (arena (fan h)) (fun l priv => arena.injective.ne (priv h).symm)
  have data : HelperFan fan x (embStk arena E) := by
    intro h z
    obtain ⟨hl,hr⟩ := kept h
    simpa only [embStk,Function.comp_apply,Function.Embedding.trans_apply,hl,hr] using live h z
  obtain ⟨q,Y,t,y,core,same,cost,output,stock,effect⟩ := run x (embDn arena v) (embStk arena E)
    data loaded (by change cleanupWeight (E.L _) (E.R _) ≤ _; rw [(kept _).1,(kept _).2]; exact compact)
  obtain ⟨z,F,placed,_,zu,projection,frame⟩ := exec_emb (body' := machine) (ι := id) arena.injective
    (fun _ => rfl) core v rfl E rfl
  subst Y
  have setupPrice (c n : ℕ) :
      (178*Copy.lifecycles.length*c+Copy.lifecycles.length*(8*n+6)+2)+max 1 Copy.lifecycles.length*(300*c) =
        (178*9*c+9*(8*n+6)+2)+2700*c := by
    rw [Copy.copy_count,show max 1 9 = 9 from rfl,← Nat.mul_assoc 9 300 c]
  rw [setupPrice] at paid
  have total := paid.seq (CleanupBound.place arena frame cost)
  have outside k (off : ∀ i, arena i ≠ k) : F.L k = S.L k ∧ F.R k = S.R k := by
    obtain ⟨l,r⟩ := frame k off
    obtain ⟨ll,rr⟩ := held k (fun i _ => off i)
    exact ⟨l.trans ll,r.trans rr⟩
  obtain ⟨last,final,n,finish,lastUser,charged,owners,restored⟩ := clear z S F _ _ total vacant outside
  have represented : HelperFan full y final := by
    intro h w
    obtain ⟨l,r⟩ := owners h
    simpa only [full,embStk,Function.comp_apply,Function.Embedding.trans_apply,l,r] using output h w
  have externalOff i (h : Fin (142081+2)) : full h ≠ ext i := by
    apply outer.injective.ne
    intro eq
    have e := congrArg Fin.val eq
    change (fan h).val = G+i.val at e
    omega
  have distinct (i : Fin 142081) : [full (i.castAdd 2),ext 4,ext 5].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true]
    exact ⟨⟨externalOff 4 _,externalOff 5 _⟩,ext.injective.ne (by decide)⟩
  obtain ⟨v,D,tPack,packed,sameUser,packCost,liveOut,words,off⟩ :=
    compactReturnedOwners machine full (ext 4) (ext 5) distinct (List.finRange _) (List.nodup_finRange _)
      (V := V) y last S final _ _ stockLimit charged represented (fun i _ => ownerStock i)
      ((restored _ (externalOff 4)).1.trans tmpLeft) ((restored _ (externalOff 4)).2.trans controls.temp)
      ((restored _ (externalOff 5)).2.trans controls.saved)
  refine ⟨v,D,_,y,((start.seq placed).seq finish).seq packed,sameUser.trans (lastUser.trans (zu.trans (same.trans user))),
    ?_,liveOut,fun i => words i (List.mem_finRange i),?_,effect⟩
  · have split : (List.ofFn bill).sum = (List.ofFn childCost).sum + (List.ofFn overhead).sum := by
      simp only [List.sum_ofFn,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [bill,price,childCost,overhead,Nat.add_assoc]
    have reorder (init headers children localBill release compact : ℕ) :
        (init+headers)+(children+localBill+1)+release+1+compact+1 =
        (init+headers)+(localBill+1)+release+1+compact+1+children := by omega
    have bound : CleanupBound S D (m+t+n+tPack) (((178*9*p.cells+9*(8*(S.R (ext 6)).length+6)+2)+2700*p.cells)+
        ((List.ofFn bill).sum+1)+4*G+1+142081*(stockLimit+14*V+19)+1) := by
      simpa only [List.length_finRange,tapeCharge,cleanupWeight] using packCost
    rw [split,controls.cutoff,length_binSyms,reorder] at bound
    exact bound
  · intro k away
    obtain ⟨hl,hr⟩ := off k (fun i _ => away (i.castAdd 2))
    exact ⟨hl.trans (restored k away).1,hr.trans (restored k away).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
