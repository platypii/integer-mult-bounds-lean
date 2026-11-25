module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideNode
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout
public import IntegerMultBounds.MathlibTM2.M6.BitCompactScalarMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

/-- Surround the framed MOVE by exactly its scalar prefix and suffix. The prefix
preserves the worker's private seed, and the child price enters the bill once. -/
theorem framedScalarMoveBlock (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    let i := selectedPhaseIndex afterCopy j
    let spec := basisOccurrence (.inr i)
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q →
    ∀ (fan : Fin (142081+2) ↪ Fin T) (move : Pr P T Q prime U),
    ∃ (code : Pr P T Q prime U) (rate : ℕ), ∀ (body : P → Pr P T Q prime U) (w W : ℕ) [NeZero (prime^w)],
    let V := (prime^w)^16*W
    ∀ (x : Fin 142081 → Fin V → ZMod 2) u S price, 0 < V → HelperFan fan x S →
    ∀ keep : Fin T → Prop,
    (∀ (a : Fin 142081 → Fin V → ZMod 2) v D, HelperFan fan a D →
      (∀ k, (∀ h, fan h ≠ k) → D.L k = S.L k ∧ D.R k = S.R k) →
      (∀ k, cleanupWeight (D.L k) (D.R k) ≤ cleanupWeight (S.L k) (S.R k)+rate*V) →
      ∃ z F n y, Exec body move (mk v D) n (mk z F) ∧ z.user = v.user ∧
        CleanupBound D F n price ∧ (∀ k, keep k → F.L k = D.L k ∧ F.R k = D.R k) ∧
        HelperFan fan (Function.update a (spec.owner stage phase) y) F ∧
        ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord w spec.edge) s,h)) =
          a (spec.owner stage phase) (copyAddress.symm (s,h))) →
    ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+rate*V) ∧ (∀ k, keep k →
        (k ∉ Set.range fan → F.L k = S.L k ∧ F.R k = S.R k) ∧
        cleanupWeight (F.L k) (F.R k) ≤ cleanupWeight (S.L k) (S.R k)+rate*V) ∧
      HelperFan fan (selectedMoveOutput (w := w) (W := W) stage phase afterCopy j x) F := by
  intro i spec
  let owner : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage phase.1 phase.2,ownerTape_injective ..⟩
  obtain ⟨need,compile⟩ := scalarOwnerLinear owner
  refine ⟨need,?_⟩
  intro P U T Q room fan move
  obtain ⟨allowed,lastAllowed⟩ := selectedPhaseGates afterCopy j
  obtain ⟨pre,preRate,enter⟩ := compile (U := U) room _ allowed
  obtain ⟨post,postRate,leave⟩ := compile (U := U) room _ lastAllowed
  refine ⟨(embProg fan Empty.elim pre).seq (move.seq (embProg fan Empty.elim post)),preRate+postRate,?_⟩
  intro body w W inst V x u S price pos live keep worker
  obtain ⟨v,D,l,start,paid,user,liveA⟩ := enter pos x (embDn fan u) (embStk fan S) live
  obtain ⟨q,E,first,_,same,projection,off⟩ := exec_emb (body' := body) (ι := Empty.elim)
    fan.injective (fun g => nomatch g) start u rfl S rfl
  subst D
  obtain ⟨z,F,n,y,core,coreUser,coreCost,coreFrame,output,reads⟩ := worker _ q E liveA off (by
    intro k
    have h := CleanupBound.place fan off paid [k] (by simp)
    change l+ (cleanupWeight (E.L k) (E.R k)+0) ≤ (cleanupWeight (S.L k) (S.R k)+0)+preRate*V at h
    rw [Nat.add_mul]
    omega)
  have checked := Geometry.Moves.phase_checked spec.edge
    (List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove) i.isLt)).1
  have moved := moveOwnerEffect_of_exec owner _ i.val spec.edge checked y reads
  change HelperFan fan (Function.update _ (owner (paidRegister i.val)) y) F at output
  rw [moved] at output
  obtain ⟨v',D',t,finish,paid',user',liveB⟩ := leave pos _ (embDn fan z) (embStk fan F) output
  obtain ⟨last,G,lastRun,_,same',projection',off'⟩ := exec_emb (body' := body) (ι := Empty.elim)
    fan.injective (fun g => nomatch g) finish z rfl F rfl
  subst D'
  refine ⟨last,G,_,first.seq (core.seq lastRun),same'.trans (user'.trans (coreUser.trans (same.trans user))),?_,?_,?_⟩
  · have total := (CleanupBound.place fan off paid).seq (coreCost.seq (CleanupBound.place fan off' paid'))
    rw [Nat.add_mul, Nat.add_left_comm price]
    exact total
  · intro k hk
    obtain ⟨ml,mr⟩ := coreFrame k hk
    constructor
    · intro outside
      have miss l (eq : fan l = k) := outside ⟨l,eq⟩
      obtain ⟨hl,hr⟩ := off' k miss
      obtain ⟨el,er⟩ := off k miss
      exact ⟨hl.trans (ml.trans el),hr.trans (mr.trans er)⟩
    · have before := CleanupBound.place fan off paid [k] (by simp)
      have after := CleanupBound.place fan off' paid' [k] (by simp)
      simp only [tapeCharge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ml,mr] at before after
      simp only [cleanupWeight,Nat.add_mul]
      omega
  · have facts := selectedPhaseIndex_spec afterCopy j
    dsimp only [selectedMoveOutput]
    rw [← facts.1,← facts.2]
    exact liveB

/-- Run the selected scalar gates with the framed recursive basis worker on the same owner bank. -/
theorem scheduledFramedScalarMove :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length),
    let spec := basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
    let index := spec.child stage phase
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := N)
    let src := (scheduledRecordPorts ports) 24
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
    let table := fun l => embProg share id (host l)
    ∃ (A B' : List (FlatCoordinateSchedule.Op 16)) (L : ℕ) (embed : Fin (N+T) ↪ Fin L)
      (fan : Fin (142081+2) ↪ Fin L) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L),
    let helper := spec.owner stage phase
    embed src = fan (helper.castAdd 2) ∧
    (∀ k, k ≠ src → ∀ i, fan i ≠ embed k) ∧
    (∀ k, k ≠ segmentSource A → ∀ i, fan i ≠ a k) ∧
    (∀ k, k ≠ segmentSource B' → ∀ i, fan i ≠ b k) ∧ CopyBasisSeedLayout embed fan A B' a b ∧
    let ext := Fin.castAddEmb 2 (n := L)
    let regs := (ports.trans embed).trans ext
    ∃ writer : WorkerBasisLayout regs, writer.OwnerTapes (fan.trans ext) ∧
    ∃ (code : Pr P (L+2) Q prime U) (setup swaps rate basisRate scalarRate : ℕ),
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let available := fun S : Stacks T prime =>
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) ∧
      ∀ j, j ∉ Set.range (rowSmall.trans base) → S.L j = [] ∧ S.R j = []
    let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let ready := fun (record : List (Fin (prime+4))) (dest : ℤ → Fin 4) (q : ℤ) => RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks (((rowSwapBlock.tapes+35)+T)) prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
    let V := M^16*W
    ∀ seed : Stacks (N+T) prime, ∃ prepared : Stacks (L+2) prime,
      let ext := Fin.castAddEmb 2 (n := L)
      let full := fan.trans ext
      embStk embed (embStk ext prepared) = seed ∧
      (∀ record (extra : Fin (N+T) → Prop),
        let X := moveRecordSeed p.w W record [] []
        (∀ i, seed.L (ports i) = X.L i ∧ seed.R (ports i) = X.R i) →
        (∀ k, (∀ i, ports i ≠ k) → seed.L k = [] ∧ (¬extra k → seed.R k = [])) →
        let written := writer.seed p.w W record
        ∀ k, written.L k = prepared.L k ∧ ((∀ l, extra l → ext (embed l) ≠ k) → written.R k = prepared.R k) ∧
          ((∃ l, extra l ∧ ext (embed l) = k) → (∀ l, regs l ≠ k) → written.R k = [])) ∧
      ∀ record dest q (initial : Fin V → ZMod 2) (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks (L+2) prime) stock,
      (∀ k, (∀ h, full h ≠ k) → S.L k = prepared.L k ∧ S.R k = prepared.R k) →
      ready record dest q initial seed → clean seed → available (embStk share seed) →
      HelperFan full x S →
      (∀ i : Fin 142081, cleanupWeight (S.L (full (i.castAdd 2))) (S.R (full (i.castAdd 2))) ≤ stock) →
      let y := selectedMoveOutput (w := p.w+1) (W := W) stage phase afterCopy j x
      ∃ z F n, Exec (fun l => embProg ext id (embProg embed id (table l))) code (mk u S) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound S F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
          3*(stock+scalarRate*V)+basisRate*V+390+scalarRate*V+142081*(stock+14*V+19)+1) ∧
        HelperFan full y F ∧
        ∀ i : Fin 142081, F.L (full (i.castAdd 2)) = [] ∧
          F.R (full (i.castAdd 2)) = List.ofFn (fun h => SparseRoleCircuit.encode (y i h)) := by
  classical
  let I := (Fin 9 × StageRun) × (b : Bool) × Fin (selectedPhaseSchedule b).1.length
  choose scalar wrap using fun i : I => framedScalarMoveBlock i.1.1 i.1.2 i.2.1 i.2.2
  choose before after basis using fun e : MoveIndex => scheduledRowBasisConversion (.inr e)
  let states := fun e => max (stateCount (FlatCoordinateCleanSchedule.program (before e)))
    (stateCount (FlatCoordinateCleanSchedule.program (after e)))
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  refine ⟨max (max (q+q) rowSwapBlock.states) (max (Finset.univ.sup scalar) (Finset.univ.sup states)),?_⟩
  intro P U T Q enough host base out apart archive baseOff outOff entry framed chain stage phase afterCopy j spec index N ports src share table
  obtain ⟨core,workers⟩ := max_le_iff.mp enough
  obtain ⟨capacity,swapRoom⟩ := max_le_iff.mp core
  obtain ⟨scalarRoom,basisRoom⟩ := max_le_iff.mp workers
  let ix : I := ((stage,phase),⟨afterCopy,j⟩)
  let e := selectedPhaseIndex afterCopy j
  have room := (Finset.le_sup (f := scalar) (Finset.mem_univ ix)).trans scalarRoom
  obtain ⟨fitsA,fitsB⟩ := max_le_iff.mp ((Finset.le_sup (f := states) (Finset.mem_univ e)).trans basisRoom)
  obtain ⟨L,embed,fan,a,b,shared,privateBank,privateA,privateB,layout,build⟩ :=
    basis e host base out apart archive baseOff outOff entry framed chain capacity swapRoom stage phase
  refine ⟨before e,after e,L,embed,fan,a,b,shared,privateBank,privateA,privateB,layout,?_⟩
  obtain ⟨move,setup,swaps,rate,basisRate,run⟩ := build fitsA fitsB
  obtain ⟨code,scalarRate,block⟩ := wrap ix room fan move
  let ext := Fin.castAddEmb 2 (n := L)
  let full := fan.trans ext
  let tmp := (0 : Fin 2).natAdd L
  let buf := (1 : Fin 2).natAdd L
  let body := fun l => embProg ext id (embProg embed id (table l))
  let pack := (List.finRange 142081).foldr (fun i tail => (compactOwner (full (i.castAdd 2)) tmp buf).seq tail)
    (.act .done : Pr P (L+2) Q prime U)
  obtain ⟨ra,rb,pa,pb,ab,fa,fb,prepare⟩ := layout
  have recordOff (k : Fin N) (ne : k.val ≠ 24) := privateBank (ports k) (fun eq => ne (congrArg Fin.val eq))
  have recordShared (k : Fin N) (eq : k.val = 24) : ∃ h, fan h = embed (ports k) :=
    ⟨_,shared.symm.trans (congrArg embed (congrArg ports (Fin.ext eq.symm)))⟩
  obtain ⟨writer,owned,matchSeed⟩ := copyWriterLayout ports embed fan (before e) (after e)
    ra rb pa pb ab fa fb recordOff recordShared
  refine ⟨writer,owned,?_⟩
  refine ⟨(embProg ext id code).seq pack,setup,swaps,rate,basisRate,scalarRate,?_⟩
  intro p blocks pos rows label wide D R smaller available price W M inst ready clean V seed
  obtain ⟨prepared,view,pre,post,empty,hl,hr⟩ := prepare (p.w+1) W seed
  refine ⟨prepared,view,fun record extra onRecord unused =>
    matchSeed p.w W record seed prepared extra onRecord unused hl hr empty,?_⟩
  intro record dest q initial x u S stock fresh stored free controls live bounded y
  have seeded k (off : ∀ h, fan h ≠ k) := fresh (ext k) (fun h => ext.injective.ne (off h))
  have separate (i : Fin 2) (k : Fin L) : ext k ≠ i.natAdd L := by
    intro eq
    have e := congrArg Fin.val eq
    change k.val = L+i.val at e
    omega
  have positive : 0 < V := by
    change 0 < (prime^(p.w+1))^16*p.stageWidth
    rw [p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  let fee := price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
    3*(stock+scalarRate*V)+basisRate*V+390+scalarRate*V
  have core : ∃ z F n, Exec (fun l => embProg embed id (table l)) code (mk (embDn ext u) (embStk ext S)) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound (embStk ext S) F n fee ∧ HelperFan fan y F := by
    suffices h : ∃ z F n, Exec (fun l => embProg embed id (table l)) code (mk (embDn ext u) (embStk ext S)) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound (embStk ext S) F n fee ∧
        (∀ k : Fin L, False → (k ∉ Set.range fan → F.L k = (embStk ext S).L k ∧ F.R k = (embStk ext S).R k) ∧
          cleanupWeight (F.L k) (F.R k) ≤ cleanupWeight ((embStk ext S).L k) ((embStk ext S).R k)+scalarRate*V) ∧
        HelperFan fan y F by
      obtain ⟨z,F,n,exec,user,paid,_,result⟩ := h
      exact ⟨z,F,n,exec,user,paid,result⟩
    apply block (fun l => embProg embed id (table l)) (p.w+1) W x (embDn ext u) (embStk ext S) _ positive live (fun _ => False)
    intro payload v E liveE unchanged growth
    let initialBank := embStk (Fin.castAddEmb 2) prepared
    have kept k (off : ∀ h, fan h ≠ k) : E.L k = initialBank.L k ∧ E.R k = initialBank.R k :=
      ⟨(unchanged k off).1.trans (seeded k off).1,(unchanged k off).2.trans (seeded k off).2⟩
    have privateSeed k ne := kept (embed k) (privateBank k ne)
    have basisWork stages bank (off : ∀ k, k ≠ segmentSource stages → ∀ i, fan i ≠ bank k)
        (start : CopyBasisWorkspace (p.w+1) W stages bank initialBank) : CopyBasisWorkspace (p.w+1) W stages bank E := by
      intro k ne h
      obtain ⟨left,right⟩ := kept (bank k) (off k ne)
      rw [left,right]
      exact start k ne h
    obtain ⟨z,F,n,y,exec,user,paid,result,action⟩ := run p blocks pos rows label wide D R smaller
      record dest q initial payload v E seed (fun k ne =>
        ⟨(privateSeed k ne).1.trans (congrArg (fun X => Stacks.L X k) view),(privateSeed k ne).2.trans (congrArg (fun X => Stacks.R X k) view)⟩)
      stored free controls liveE (basisWork (before e) a privateA pre) (basisWork (after e) b privateB post)
    refine ⟨z,F,n,y,exec,user,?_,fun _ h => h.elim,result,action⟩
    intro js nd
    apply (paid js nd).trans
    have atSrc := bounded (spec.owner stage phase)
    change cleanupWeight (S.L (ext (fan _))) (S.R (ext (fan _))) ≤ stock at atSrc
    rw [← shared] at atSrc
    have limit := (growth (embed src)).trans (Nat.add_le_add_right atSrc _)
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left 3 limit) _) _) _) _
  obtain ⟨v,E,n,exec,user,paid,data⟩ := core
  obtain ⟨z,F,placed,_,same,projection,frame⟩ := exec_emb (body' := body) (ι := id) ext.injective
    (fun _ => rfl) exec u rfl S rfl
  subst E
  have freeScratch i := fresh (i.natAdd L) (fun h => separate i (fan h))
  have scratch i := frame (i.natAdd L) (separate i)
  have regs (i : Fin 142081) : [full (i.castAdd 2),tmp,buf].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true]
    exact ⟨⟨separate 0 _,separate 1 _⟩,(Fin.natAddEmb L).injective.ne (by decide : (0 : Fin 2) ≠ 1)⟩
  obtain ⟨last,G,t,packed,lastUser,cost,out,words,_⟩ := compactReturnedOwners body full tmp buf regs
    (List.finRange _) (List.nodup_finRange _) y z S F n fee stock (CleanupBound.place ext frame paid) data
    (fun i _ => bounded i) ((scratch 0).1.trans ((freeScratch 0).1.trans (empty 0).1))
    ((scratch 0).2.trans ((freeScratch 0).2.trans (empty 0).2)) ((scratch 1).2.trans ((freeScratch 1).2.trans (empty 1).2))
  exact ⟨last,G,n+t,placed.seq packed,lastUser.trans (same.trans user),by simpa only [List.length_finRange] using cost,
    out,fun i => words i (List.mem_finRange i)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
