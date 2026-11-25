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
    (privateBank : ∀ j k, k ≠ src → ∀ i, owners j i ≠ embed j k)
    (layout : ∀ j, CopyBasisSeedLayout (embed j) (owners j) (A j) (B j) (a j) (b j)) :
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (program : Pr R G Q prime U)
      (reverseBank : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin G)
      (forwardBank : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin G)
      (workerBank : CopyIndex → Fin ((rowSwapBlock.tapes+35)+T) ↪ Fin G),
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
    (∀ j k, k ≠ src → prepared.L (workerBank j k) = worker.L k ∧ prepared.R (workerBank j k) = worker.R k) ∧ ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ k, (∀ i, fan i ≠ k) → S.L k = prepared.L k ∧ S.R k = prepared.R k) →
    cleanupWeight (S.L (fan helper)) (S.R (fan helper)) ≤ 2*V+4 →
    ∃ z F t y, Exec body program (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((List.ofFn bill).sum+1) ∧ HelperFan fan y F ∧
      cleanupWeight (F.L (fan helper)) (F.R (fan helper)) ≤ 2*V+4 ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y := by
  classical
  let ext := fun j : CopyIndex => Fin.castAddEmb 2 (n := L j)
  obtain ⟨G,fan,R,body,program,place,atOwner,_,apart,sweep⟩ := sharedCompactCopyWindows stage phase
    (fun j => L j+2) (fun j => (owners j).trans (ext j)) (fun _ => P)
    (fun j i => embProg (ext j) id (embProg (embed j) id (table i))) code
  let workerBank := fun j => ((embed j).trans (ext j)).trans (place j)
  choose ra rb pa pb ab fa fb seed using layout
  let placed j := (ext j).trans (place j)
  refine ⟨G,fan,R,body,program,(fun j => (ra j).trans (placed j)),(fun j => (rb j).trans (placed j)),workerBank,?_,?_,?_⟩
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
  refine ⟨prepared,shared,?_,?_,?_,windows (p.w+1) (M^112*p.B) p.stageFactor bill ?_⟩
  · intro j i
    obtain ⟨left,right⟩ := atPrivate j (ra j i) (fun h => fa j h i)
    exact ⟨left.trans ((congrFun (hl j) _).trans ((basis j).2.1 i).1),
      right.trans ((congrFun (hr j) _).trans ((basis j).2.1 i).2)⟩
  · intro j i
    obtain ⟨left,right⟩ := atPrivate j (rb j i) (fun h => fb j h i)
    exact ⟨left.trans ((congrFun (hl j) _).trans ((basis j).2.2 i).1),
      right.trans ((congrFun (hr j) _).trans ((basis j).2.2 i).2)⟩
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
      ∀ j, j ∉ Set.range (rowSmall.trans base) → parent.L j = [] ∧ parent.R j = [] := by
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
    have free := offHeader l (fun j eq => by
      apply off
      subst l
      fin_cases j <;> exact ⟨_,rfl⟩)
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
    (∀ j k, k.val ≠ 24 → prepared.L (recordBank j k) = record.L k ∧ prepared.R (recordBank j k) = record.R k) ∧
    (∀ j h, prepared.R (slot (j,h)) = caller.R (header h)) ∧ ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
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
  obtain ⟨G,fan,R,body,program,reverseBank,forwardBank,workerBank,atSource,privateSlot,sweep⟩ := preparedRowCopySweep stage phase table ports src share L
    embed owners A B a b code shared privateBank layout
  let bank := fun j => share.trans (workerBank j)
  refine ⟨G,fan,R,body,program,A,B,reverseBank,forwardBank,bank,(fun j => ports.trans (workerBank j)),setup,swaps,rate,basisRate,?_⟩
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
      exact ⟨hl.trans (ready.2 k off).1,hr.trans (ready.2 k off).2⟩
  obtain ⟨prepared,shared,reverseContents,forwardContents,contents,run⟩ := sweep p available price setup swaps rate basisRate
    (fun j => execute j p blocks pos rows before wide D R smaller) worker record
    (fun _ => blank) 0 (fun _ => 0) stored (fun k hk =>
      ⟨(onRecord k).1.trans (old.2 k hk).1,(onRecord k).2.trans (old.2 k hk).2⟩) ctrl ownersIn
  refine ⟨prepared,shared,reverseContents,forwardContents,?_,fun j h => ?_,run⟩
  · intro j k ne
    obtain ⟨hl,hr⟩ := contents j (ports k) (fun eq => ne (congrArg Fin.val eq))
    exact ⟨hl.trans (onRecord k).1,hr.trans (onRecord k).2⟩
  apply (contents j _ (off h)).2.trans
  have ne : header h ≠ rowSource := (by decide : ∀ i, header i ≠ rowSource) h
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

end IntegerMultBounds.MathlibTM2.M6.BitNode
