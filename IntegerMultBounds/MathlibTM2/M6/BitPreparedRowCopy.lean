module

public import IntegerMultBounds.MathlibTM2.M6.BitRowCopyFanout

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopySweep

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-! Prepare both private basis banks once for any incoming shared owner data. -/
theorem preparedRowCopyFanout {P U : Type} {T L Q : ℕ}
    (table : P → Pr P (((rowSwapBlock.tapes+35)+T)) Q prime U) (code : Pr P (L+2) Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin (((rowSwapBlock.tapes+35)+T))) (src : Fin (((rowSwapBlock.tapes+35)+T))) (share : Fin T ↪ Fin (((rowSwapBlock.tapes+35)+T)))
    (embed : Fin (((rowSwapBlock.tapes+35)+T)) ↪ Fin L) (fan : Fin (142081+2) ↪ Fin L)
    (A B' : List (FlatCoordinateSchedule.Op 16)) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L)
    (stage : Fin 9) (phase : StageRun) (j : CopyIndex) (available : Stacks T prime → Prop)
    (p : CutoffNodeInput) (price setup swaps rate basisRate : ℕ)
    (layout : CopyBasisSeedLayout embed fan A B' a b)
    (run : RowCopyFanoutEffect table code ports src share embed fan A B' a b stage phase j available p price setup swaps rate basisRate) :
    let ext := Fin.castAddEmb 2 (n := L)
    let full := fan.trans ext
    let helper := Fin.last 142080
    let life := Copy.lifecycles[j.val]'j.isLt
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let ready := fun (record : List (Fin (prime+4))) (dest : ℤ → Fin 4) (q : ℤ) => RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks (((rowSwapBlock.tapes+35)+T)) prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
    let V := M^16*W
    ∀ worker, ∃ prepared : Stacks (L+2) prime,
      embStk embed (embStk ext prepared) = worker ∧
      ∀ record dest q initial (x : Fin 142081 → Fin V → ZMod 2) u initialStacks,
        ready record dest q initial worker → clean worker → available (embStk share worker) →
        HelperFan full x initialStacks →
        (∀ k, (∀ j, full j ≠ k) → initialStacks.L k = prepared.L k ∧ initialStacks.R k = prepared.R k) →
        cleanupWeight (initialStacks.L (full (helper.castAdd 2))) (initialStacks.R (full (helper.castAdd 2))) ≤ 2*V+4 →
        let loadCost := 75*V*142088+6
        let localCost := 76*(life.targets.length+2)*V*142088+12
        ∃ z F n out, Exec (fun j => embProg ext id (embProg embed id (table j))) code (mk u initialStacks) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound initialStacks F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
            basisRate*V+390+39*loadCost+13*localCost+22*V+35) ∧
          HelperFan full out F ∧ cleanupWeight (F.L (full (helper.castAdd 2))) (F.R (full (helper.castAdd 2))) = 2*V+4 ∧
          (∀ j : Fin 2, F.L (j.natAdd L) = [] ∧ F.R (j.natAdd L) = []) ∧ CopyFanoutEffect stage phase.1 phase.2 life (List.getElem_mem ..)
            (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x out := by
  intro ext full helper life W M inst ready clean V worker
  obtain ⟨_,_,_,_,_,_,_,seed⟩ := layout
  obtain ⟨prepared,view,pre,post,empty,_⟩ := seed (p.w+1) W worker
  refine ⟨prepared,view,?_⟩
  intro record dest q initial x u S stored free controls live frame compact
  exact run record dest q initial x u S prepared empty (view ▸ stored) (view ▸ free)
    (view ▸ controls) pre post live frame compact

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
    (layout : ∀ j, CopyBasisSeedLayout (embed j) (owners j) (A j) (B j) (a j) (b j)) :
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (program : Pr R G Q prime U),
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
    embStk fan prepared = ownersIn ∧ ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ k, (∀ i, fan i ≠ k) → S.L k = prepared.L k ∧ S.R k = prepared.R k) →
    cleanupWeight (S.L (fan helper)) (S.R (fan helper)) ≤ 2*V+4 →
    ∃ z F t y, Exec body program (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((List.ofFn bill).sum+1) ∧ HelperFan fan y F ∧
      cleanupWeight (F.L (fan helper)) (F.R (fan helper)) ≤ 2*V+4 ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y := by
  classical
  let ext := fun j : CopyIndex => Fin.castAddEmb 2 (n := L j)
  obtain ⟨G,fan,R,body,program,_,_,_,sweep⟩ := sharedCompactCopyWindows stage phase
    (fun j => L j+2) (fun j => (owners j).trans (ext j)) (fun _ => P)
    (fun j i => embProg (ext j) id (embProg (embed j) id (table i))) code
  refine ⟨G,fan,R,body,program,?_⟩
  intro p available price setup swaps rate basisRate runs W M inst V helper bill worker record dest q initial stored clean controls ownersIn
  choose seeds view execute using fun j => preparedRowCopyFanout table (code j) ports src share
    (embed j) (owners j) (A j) (B j) (a j) (b j) stage phase j available p (price j) (setup j)
    (swaps j) (rate j) (basisRate j) (layout j) (runs j) worker
  obtain ⟨prepared,shared,_,windows⟩ := sweep seeds ownersIn
  refine ⟨prepared,shared,windows (p.w+1) (M^112*p.B) p.stageFactor bill ?_⟩
  intro j x u S live frame compact
  obtain ⟨z,F,t,y,run,user,paid,out,stock,_,effect⟩ :=
    execute j record dest q initial x u S stored clean controls live frame compact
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

private theorem rowParentSeed {T : ℕ} (base : Fin rowT ↪ Fin T) (p : CutoffNodeInput) :
    ∃ parent : Stacks T prime,
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base parent) ∧
      ∀ j, j ∉ Set.range (rowSmall.trans base) → parent.L j = [] ∧ parent.R j = [] := by
  classical
  let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
  obtain ⟨seed,seedReady,_,offHeader⟩ := parentControlSeed p r rowDirectory (rowRegisters 38)
    rowCounters rowTemp rowBuffer (by decide) (List.replicate p.w 0) (by simp)
  obtain ⟨parent,view,empty⟩ := extendRowSeed base seed
  refine ⟨parent,?_⟩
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
      (program : Pr R G Q prime U) (setup swaps rate basisRate : CopyIndex → ℕ),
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
    ∀ ownersIn, ∃ prepared : Stacks G prime,
    embStk fan prepared = ownersIn ∧ ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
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
  obtain ⟨G,fan,R,body,program,sweep⟩ := preparedRowCopySweep stage phase table ports src share L
    embed owners A B a b code layout
  refine ⟨G,fan,R,body,program,setup,swaps,rate,basisRate,?_⟩
  intro p blocks pos rows before wide D R smaller price W M inst V helper bill
  let available := fun S : Stacks T prime =>
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) ∧
      ∀ j, j ∉ Set.range (rowSmall.trans base) → S.L j = [] ∧ S.R j = []
  obtain ⟨parent,ready⟩ := rowParentSeed base p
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
  exact sweep p available price setup swaps rate basisRate
    (fun j => execute j p blocks pos rows before wide D R smaller) worker record
    (fun _ => blank) 0 (fun _ => 0) stored (fun k hk =>
      ⟨(onRecord k).1.trans (old.2 k hk).1,(onRecord k).2.trans (old.2 k hk).2⟩) ctrl

end IntegerMultBounds.MathlibTM2.M6.BitNode
