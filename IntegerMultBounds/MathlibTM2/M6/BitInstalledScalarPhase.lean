module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledScalarBlock
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout
public import IntegerMultBounds.MathlibTM2.M6.BitWindowWorkerSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)


/-- Run one scalar block on a private bank, then materialize its output owners.
Compaction charges the incoming stock and preserves the coefficient of the block's recursive bill. -/
private theorem compactScalarBlock {T Q k : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (fan : Fin (k+2) ↪ Fin T) :
    let ext := Fin.castAddEmb 2 (n := T)
    let full := fan.trans ext
    let host := fun j => embProg ext id (body j)
    ∃ window : Pr P (T+2) Q prime U, ∀ {V : ℕ} (out : Fin k → Fin V → ZMod 2) u S price stock,
      (∀ i : Fin k, cleanupWeight (S.L (full (i.castAdd 2))) (S.R (full (i.castAdd 2))) ≤ stock) →
      (∀ j : Fin 2, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      (∃ v D t, Exec body code (mk (embDn ext u) (embStk ext S)) t (mk v D) ∧
        v.user = u.user ∧ CleanupBound (embStk ext S) D t price ∧ HelperFan fan out D) →
      ∃ z F n, Exec host window (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+k*(stock+14*V+19)+1) ∧ HelperFan full out F ∧
        ∀ i : Fin k, cleanupWeight (F.L (full (i.castAdd 2))) (F.R (full (i.castAdd 2))) = 2*V+4 := by
  intro ext full host
  let tmp := (0 : Fin 2).natAdd T
  let buf := (1 : Fin 2).natAdd T
  have apart (i : Fin T) (j : Fin 2) : ext i ≠ j.natAdd T := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+j.val at h
    omega
  have regs (i : Fin k) : [full (i.castAdd 2),tmp,buf].Nodup := by
    simp [full,tmp,buf,List.nodup_cons,apart,Fin.natAdd_inj]
  let compact : Pr P (T+2) Q prime U := (List.finRange k).foldr (fun i tail => (compactOwner (full (i.castAdd 2)) tmp buf).seq tail) (.act .done)
  refine ⟨(embProg ext id code).seq compact,?_⟩
  intro V out u S price stock bounded empty window
  obtain ⟨v,D,t,run,same,paid,live⟩ := window
  obtain ⟨w,E,exec,_,wu,view,frame⟩ := exec_emb (body' := host) (ι := id) ext.injective
    (fun _ => rfl) run u rfl S rfl
  subst D
  have free j := And.intro ((frame _ (fun i => apart i j)).1.trans (empty j).1)
    ((frame _ (fun i => apart i j)).2.trans (empty j).2)
  obtain ⟨z,F,n,finish,user,cost,represented,words,_⟩ := compactReturnedOwners host full tmp buf regs
    (List.finRange k) (List.nodup_finRange _) out w S E t price stock (CleanupBound.place ext frame paid)
    live (fun i _ => bounded i) (free 0).1 (free 0).2 (free 1).2
  refine ⟨z,F,_,exec.seq finish,user.trans (wu.trans same),by simpa only [List.length_finRange] using cost,represented,?_⟩
  intro i
  obtain ⟨l,r⟩ := words i (List.mem_finRange i)
  simp [cleanupWeight,l,r]

/-- Sequence all selected blocks on one fan. The two compaction tapes per window
start in its private seed. Subsequent windows inherit the same owner stock bound. -/
theorem sharedScalarPhase {Q : ℕ} {U : Type} (stage : Fin 9) (phase : StageRun) (afterCopy : Bool) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∀ (H : J → ℕ) (owners : ∀ j, Fin (142081+2) ↪ Fin (H j)) (P : J → Type)
      (body : ∀ j, P j → Pr (P j) (H j) Q prime U) (block : ∀ j, Pr (P j) (H j) Q prime U),
    ∃ (N : ℕ) (fan : Fin (142081+2) ↪ Fin N) (R : Type) (host : R → Pr R N Q prime U)
      (code : Pr R N Q prime U) (bank : ∀ j, Fin (H j+2) ↪ Fin N),
    let full := fun j => (owners j).trans (Fin.castAddEmb 2)
    (∀ k, (∀ i, fan i ≠ k) → ∃ j l, (∀ i, full j i ≠ l) ∧ bank j l = k) ∧
    (∀ j l, (∀ i, full j i ≠ l) → (∀ i, fan i ≠ bank j l) ∧ ∀ m, m ≠ j → ∀ k, bank m k ≠ bank j l) ∧
    (∀ (image : ∀ j, Stacks (H j+2) prime) (shared : Stacks (142081+2) prime),
      ∃ F : Stacks N prime, embStk fan F = shared ∧ ∀ j l, (∀ i, full j i ≠ l) →
        F.L (bank j l) = (image j).L l ∧ F.R (bank j l) = (image j).R l) ∧
    ∀ (seed : ∀ j, Stacks (H j) prime) (shared : Stacks (142081+2) prime),
    ∃ prepared : Stacks N prime, embStk fan prepared = shared ∧
      (∀ j l, (∀ i, owners j i ≠ l) → prepared.L (bank j (l.castAdd 2)) = (seed j).L l ∧
        prepared.R (bank j (l.castAdd 2)) = (seed j).R l) ∧
      (∀ j (l : Fin 2), prepared.L (bank j (l.natAdd (H j))) = [] ∧ prepared.R (bank j (l.natAdd (H j))) = []) ∧
    ∀ w W (price : J → ℕ),
      let V := (prime^w)^16*W
      let stock := 2*V+4
      let X := Fin 142081 → Fin V → ZMod 2
      let step := fun j (x : X) => selectedMoveOutput (w := w) (W := W) stage phase afterCopy j x
      (∀ j (x : X) u S, HelperFan (owners j) x S →
        (∀ l, (∀ i, owners j i ≠ l) → S.L l = (seed j).L l ∧ S.R l = (seed j).R l) →
        (∀ i : Fin 142081, cleanupWeight (S.L (owners j (i.castAdd 2))) (S.R (owners j (i.castAdd 2))) ≤ stock) →
        ∃ z F t, Exec (body j) (block j) (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F t (price j) ∧ HelperFan (owners j) (step j x) F) →
      ∀ (x : X) u S, HelperFan fan x S →
        (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
        (∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ stock) →
        ∃ z F t, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F t ((List.ofFn (fun j => price j+142081*(stock+14*V+19)+1)).sum+1) ∧
          HelperFan fan (invocationPhaseOutput (w := w) (W := W) stage phase afterCopy x) F ∧
          ∀ i : Fin 142081, cleanupWeight (F.L (fan (i.castAdd 2))) (F.R (fan (i.castAdd 2))) ≤ stock := by
  intro J H owners P body block
  classical
  let ext (j : J) := Fin.castAddEmb 2 (n := H j)
  let full j := (owners j).trans (ext j)
  let worker j (f : P j) := embProg (ext j) id (body j f)
  choose window compact using fun j => compactScalarBlock (body j) (block j) (owners j)
  obtain ⟨N,fan,bank,atOwner,cover,prepare,apart⟩ := copyWindowBanks (fun j => H j+2) full
  let host := fun g : (j : J) × P j => embProg (bank g.1) (Sigma.mk g.1) (worker g.1 g.2)
  let placed := fun j => embProg (bank j) (Sigma.mk j) (window j)
  refine ⟨N,fan,_,host,(List.finRange _).foldr (fun j tail => (placed j).seq tail) (.act .done),bank,cover,apart,(fun image shared => prepare shared image),?_⟩
  intro seed shared
  let initial j : Stacks (H j+2) prime := ⟨(seed j).inp,(seed j).out,Fin.addCases (seed j).L (fun _ => []),
    Fin.addCases (seed j).R (fun _ => [])⟩
  obtain ⟨prepared,view,saved⟩ := prepare shared initial
  have privateSlot j l (off : ∀ i, owners j i ≠ l) : ∀ i, full j i ≠ l.castAdd 2 :=
    fun i => (ext j).injective.ne (off i)
  have scratch j (l : Fin 2) : ∀ i, full j i ≠ l.natAdd (H j) := by
    intro i eq
    have h := congrArg Fin.val eq
    change (owners j i).val = H j+l.val at h
    omega
  refine ⟨prepared,view,fun j l off => ?_,fun j l => ?_,?_⟩
  · simpa [initial] using saved j _ (privateSlot j l off)
  · simpa [initial] using saved j _ (scratch j l)
  intro w W price V stock X step blocks x u S live fresh bounded
  let ready := fun (a : X) (E : Stacks N prime) => HelperFan fan a E ∧
    ∀ i : Fin 142081, cleanupWeight (E.L (fan (i.castAdd 2))) (E.R (fan (i.castAdd 2))) ≤ stock
  let privateSeed := fun j (E : Stacks N prime) => ∀ l, (∀ i, full j i ≠ l) →
    E.L (bank j l) = (initial j).L l ∧ E.R (bank j l) = (initial j).R l
  let bill := fun j => price j+142081*(stock+14*V+19)+1
  let trace := fun (ls : List J) (a b : X) => ls.foldr (fun j tail x => ∃ y, y = step j x ∧ tail y) (fun x => x = b) a
  have project j (E : Stacks N prime) : embStk (full j) (embStk (bank j) E) = embStk fan E := by
    simp only [embStk,Function.comp_def,atOwner]
  obtain ⟨z,F,t,y,exec,paid,user,done,effect⟩ := scheduledWindows_exec true host (fun j x y => y = step j x)
    trace (fun _ => rfl) (fun _ _ _ y _ e tail => ⟨y,e,tail⟩) ready privateSeed bill placed (fun _ => 0) (by
      intro j data v E ok clean
      let D := embStk (bank j) E
      have size (i : Fin 142081) : cleanupWeight (D.L (full j (i.castAdd 2))) (D.R (full j (i.castAdd 2))) ≤ stock := by
        simpa only [D,embStk,Function.comp_apply,atOwner] using ok.2 i
      have represented : HelperFan (full j) data D := by simpa only [D,HelperFan,project] using ok.1
      obtain ⟨q,G,m,run,same,cost,out,small⟩ := compact j (step j data) (embDn (bank j) v) D (price j) stock size
        (fun l => by simpa [D,embStk,initial] using clean _ (scratch j l)) (blocks j data _ _ represented
          (fun l off => by simpa [D,ext,embStk,initial] using clean _ (privateSlot j l off)) size)
      obtain ⟨last,F,placedRun,_,user,view,off⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
        (bank j).injective (fun _ => rfl) run v rfl E rfl
      subst G
      refine ⟨last,F,m,step j data,placedRun,CleanupBound.place (bank j) off cost,user.trans same,⟨?_,?_⟩,rfl,?_⟩
      · change HelperFan (full j) (step j data) (embStk (bank j) F) at out
        simpa only [HelperFan,project] using out
      · intro i
        rw [← atOwner j (i.castAdd 2)]
        exact (small i).le
      · intro i ne prev l outside
        obtain ⟨hl,hr⟩ := off _ ((apart i l outside).2 j ne.symm)
        exact ⟨hl.trans (prev l outside).1,hr.trans (prev l outside).2⟩)
    (List.finRange _) (List.nodup_finRange _) x u S ⟨live,bounded⟩ (fun j _ l outside => by
      obtain ⟨hl,hr⟩ := fresh _ (apart j l outside).1
      exact ⟨hl.trans (saved j l outside).1,hr.trans (saved j l outside).2⟩)
  have eq := (invocationPhaseOutput_fold (w := w) (W := W) stage phase afterCopy x (fun a => a = y)).mp
    (by simpa only [InvocationPhaseTrace] using effect)
  exact ⟨z,F,t,exec,user,by simpa only [List.ofFn_eq_map,Nat.add_zero,workerCost,ite_true,bill] using paid,eq ▸ done.1,done.2⟩

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
local notation "B" => rowSwapBlock.tapes+35

/-- Both scalar phases execute from prepared private banks, with every selected child charged at its directory position. -/
private theorem preparedScalarPhase {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ),
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let payload := caller source
    let tmp := caller temp
    let buf := caller buffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let place := Fin.castAddEmb 10 (n := T+N)
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    rowSwapBlock.states ≤ Q →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    let H := (T+N)+10
    let worker := fun j => embProg place id (host j)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let table := fun j => embProg share id (worker j)
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∃ (L : ℕ) (fan : Fin (142081+2) ↪ Fin L) (R' : Type) (machine : R' → Pr R' L Q prime U)
      (code : Pr R' L Q prime U) (writer : Pr Empty (L+7) Q prime U) (location : J → Fin (B+H) ↪ Fin L) (target : J × Fin 8 ↪ Fin L) (setup swaps rate basisRate : J → ℕ),
    (∀ i, target i = location i.1 ((place (parentMoveHeaders r fields cut i.2)).natAdd B)) ∧
    (∀ i h, fan h ≠ target i) ∧
    (∀ i j k, location j (ports k) ≠ target i) ∧
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun j : J => phaseChildPositions.choose (stage,phase,selectedPhaseIndex afterCopy j)
      (∀ j, p.cutoff < (scheduledChild prime p.node (child j)).width) →
      (∀ j, 4096*p.cutoff < 49*(nodeChildren5[(child j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p (child j)) →
      let valid := fun S : Stacks H prime =>
        MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
      let W := p.stageWidth
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := 16)
        (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
      let clean := fun S : Stacks (B+H) prime => ∀ k : Fin B, 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
      let V := M^16*W
      let stock := 2*V+4
      let bill := fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (child j))+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
        3*stock+basisRate j*V+390
      ∀ record dest q initial (seed : Stacks (B+H) prime) shared,
        ready record dest q initial seed → clean seed → valid (embStk share seed) →
        ∃ prepared image : Stacks L prime, embStk fan prepared = shared ∧
        PhaseSeedExec writer fan (selectedPhaseSchedule afterCopy).1.length p image ∧
        (∀ i, prepared.R (target i) = seed.R ((place (parentMoveHeaders r fields cut i.2)).natAdd B)) ∧
        (∀ (extra : Fin (B+H) → Prop),
          (∀ k, seed.L (ports k) = (moveRecordSeed p.w W record [] []).L k ∧
            seed.R (ports k) = (moveRecordSeed p.w W record [] []).R k) →
          record = binSyms p.root.width.size p.cutoff →
          (∀ k, (∀ h, ports h ≠ k) → seed.L k = [] ∧ (¬extra k → seed.R k = [])) →
          ∀ l, (∀ i, fan i ≠ l) → image.L l = prepared.L l ∧
            ((∀ j k, extra k → location j k ≠ l) → image.R l = prepared.R l) ∧
            ((∃ j k, extra k ∧ location j k = l) → (∀ j k, location j (ports k) ≠ l) → image.R l = [])) ∧
        ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
          (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
          (∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ stock) →
          ∃ z F t, Exec machine code (mk u S) t (mk z F) ∧ z.user = u.user ∧
            CleanupBound S F t ((List.ofFn (fun j => bill j+142081*(stock+14*V+19)+1)).sum+1) ∧
            HelperFan fan (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x) F ∧
            ∀ i : Fin 142081, cleanupWeight (F.L (fan (i.castAdd 2))) (F.R (fan (i.castAdd 2))) ≤ stock := by
  classical
  obtain ⟨states,build⟩ := installedScalarMoveBlock (U := U) (K := K) blocks stage phase afterCopy registers directory counters split source temp buffer unique sourceOff
  refine ⟨states,?_⟩
  intro Q enough
  obtain ⟨N,P,D,R,install⟩ := build enough
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  obtain ⟨dst,host,labels,closure,make⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  refine ⟨dst,host,labels,closure,?_⟩
  intro H worker ports owner share table J
  choose A B' L embed fan a b atOwner privateBank privateA privateB layout code setup swaps rate basisRate execute using make
  let body := fun j k => embProg (embed j) id (table k)
  obtain ⟨G,full,F,machine,program,bank',cover,apartBanks,allocate,prepare⟩ := sharedScalarPhase stage phase afterCopy L fan (fun _ => Label) body code
  choose ra rb pa pb ab fa fb seedWindow using layout
  let ext := fun j : J => Fin.castAddEmb 2 (n := L j)
  let ownerBank := fun j => (fan j).trans (ext j)
  have off j (k : Fin B) (ne : k.val ≠ 24) := privateBank j (ports k) (fun eq => ne (congrArg Fin.val eq))
  have sharedSlot j (k : Fin B) (atSrc : k.val = 24) : ∃ h, fan j h = embed j (ports k) := by
    refine ⟨_,(atOwner j).symm.trans ?_⟩
    exact congrArg (embed j) (Fin.ext atSrc.symm)
  choose writers owned matchSeed using fun j : J => copyWriterLayout ports (embed j) (fan j) (A j) (B' j)
    (ra j) (rb j) (pa j) (pb j) (ab j) (fa j) (fb j) (off j) (sharedSlot j)
  obtain ⟨writer,write⟩ := allocatedPhaseSeed (U := U) (Q := Q) (fun j : J => L j+2)
    (fun j => (ports.trans (embed j)).trans (ext j)) writers ownerBank owned full bank' cover apartBanks
  let location j := ((embed j).trans (ext j)).trans (bank' j)
  let header := parentMoveHeaders r fields cut
  have resetMap : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
      (registers 38) counters temp buffer).map caller = parentMoveReset r fields cut count tmp buf := by
    simp only [parentMoveReset,parentMoveHeaders,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have distinct := resetMap ▸ unique.map caller.injective
  let slots : Fin 8 ↪ Fin (T+N) := ⟨header,List.nodup_ofFn.mp (List.nodup_append.mp distinct).1⟩
  let entry := slots.trans (place.trans (Fin.natAddEmb B))
  let localPort j := entry.trans ((embed j).trans (ext j))
  have priv j k : ∀ h, ownerBank j h ≠ localPort j k := by
    intro h
    apply (ext j).injective.ne
    apply privateBank j
    intro eq
    have e := congrArg Fin.val eq
    change rowSwapBlock.tapes+35+_ = 24 at e
    omega
  let port := fun i : J × Fin 8 => bank' i.1 (localPort i.1 i.2)
  have inject : Function.Injective port := by
    rintro ⟨j,k⟩ ⟨m,l⟩ eq
    by_cases h : j = m
    · subst m
      exact congrArg (Prod.mk j) ((localPort j).injective ((bank' j).injective eq))
    · exact ((apartBanks m _ (priv m l)).2 j h _ eq).elim
  let target : J × Fin 8 ↪ Fin G := ⟨port,inject⟩
  refine ⟨G,full,F,machine,program,writer,location,target,setup,swaps,rate,basisRate,fun _ => rfl,
    fun i => (apartBanks i.1 _ (priv i.1 i.2)).1,?_,?_⟩
  · intro i j k eq
    by_cases h : j = i.1
    · subst j
      have clash := (location i.1).injective eq
      have val := congrArg Fin.val clash
      change k.val = B+_ at val
      omega
    · exact (apartBanks i.1 _ (priv i.1 i.2)).2 j h _ eq
  intro p pos rows label headers child active recurse valid W M inst ready clean V stock bill record dest q initial seed shared words vacant controls
  choose window view before after scratch hLeft hRight using fun j => seedWindow j (p.w+1) W seed
  let localSeed j := embStk (Fin.castAddEmb 2) (window j)
  obtain ⟨prepared,sharedView,localView,scratchView,sweep⟩ := prepare localSeed shared
  let basisSeed := fun j : J => (writers j).seed p.w W (binSyms p.root.width.size p.cutoff)
  obtain ⟨image,_,basisView⟩ := allocate basisSeed shared
  refine ⟨prepared,image,sharedView,write p image basisView,?_,?_,sweep (p.w+1) W bill ?_⟩
  · intro i
    obtain ⟨_,h⟩ := localView i.1 (embed i.1 (entry i.2))
      (fun k eq => priv i.1 i.2 k (congrArg (ext i.1) eq))
    exact h.trans (congrFun (congrArg Stacks.R (view i.1)) _)
  · intro extra onRecord eq unused l outside
    subst record
    obtain ⟨j,k,priv,rfl⟩ := cover l outside
    have same := matchSeed j p.w W _ seed (window j) extra onRecord unused (hLeft j) (hRight j) (scratch j) k
    have actual : prepared.L (bank' j k) = (window j).L k ∧ prepared.R (bank' j k) = (window j).R k := by
      revert priv
      refine Fin.addCases (fun i priv => ?_) (fun i _ => ?_) k
      · exact localView j i (fun h eq => priv h (congrArg (ext j) eq))
      · obtain ⟨l,r⟩ := scratchView j i
        exact ⟨l.trans (scratch j i).1.symm,r.trans (scratch j i).2.symm⟩
    obtain ⟨left,right⟩ := basisView j k priv
    refine ⟨left.trans (same.1.trans actual.1.symm),fun miss => right.trans ((same.2.1 ?_).trans actual.2.symm),?_⟩
    · intro m hm eq
      exact miss j m hm (congrArg (bank' j) eq)
    · rintro ⟨i,m,hm,eq⟩ away
      have ij : i = j := by
        by_contra ne
        exact (apartBanks j k priv).2 i ne _ eq
      subst i
      exact right.trans (same.2.2 ⟨m,hm,(bank' j).injective eq⟩ (fun l h => away j l (congrArg (bank' j) h)))
  intro j x u S live fresh compact
  let spec := basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
  have wide (above : 4096*p.cutoff < 49*((spec.hi-spec.lo)*(p.w+1))) := recurse j (by
    change 4096*p.cutoff < 49*(nodeChildren5[(spec.child stage phase).val]*(p.w+1))
    rw [spec.rank]; exact above)
  have saved k (off : k ≠ (scheduledRecordPorts ports) 24) :=
    fresh _ (privateBank j k off)
  have seedAt k : (localSeed j).L (embed j k) = seed.L k ∧ (localSeed j).R (embed j k) = seed.R k :=
    ⟨congrFun (congrArg Stacks.L (view j)) k,congrFun (congrArg Stacks.R (view j)) k⟩
  obtain ⟨z,F,t,run,user,paid,out⟩ := execute j p pos rows label headers (active j) wide record dest q initial x u S seed
    (fun k off => ⟨(saved k off).1.trans (seedAt k).1,(saved k off).2.trans (seedAt k).2⟩)
    words vacant controls live (fun l ne h => by
      obtain ⟨hl,hr⟩ := fresh _ (privateA j l ne)
      rw [hl,hr]; exact before j l ne h) (fun l ne h => by
      obtain ⟨hl,hr⟩ := fresh _ (privateB j l ne)
      rw [hl,hr]; exact after j l ne h)
  refine ⟨z,F,t,run,user,?_,out⟩
  intro js nd
  apply (paid js nd).trans
  apply Nat.add_le_add_left
  have bound := compact (spec.owner stage phase)
  rw [← atOwner j] at bound
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 bound) _) _) _

/-- Load the selected scalar phase from live parent tapes and execute it on its shared owner fan. -/
theorem installedScalarPhase {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ),
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let payload := caller source
    let tmp := caller temp
    let buf := caller buffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let place := Fin.castAddEmb 10 (n := T+N)
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    rowSwapBlock.states ≤ Q →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    let H := (T+N)+10
    let worker := fun j => embProg place id (host j)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let table := fun j => embProg share id (worker j)
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∃ (L : ℕ) (fan : Fin (142081+2) ↪ Fin L) (R' : Type) (machine : R' → Pr R' L Q prime U)
      (target : J × Fin 8 ↪ Fin L) (setup swaps rate basisRate : J → ℕ),
    ∀ {Z : ℕ} (outer : Fin (L+7) ↪ Fin Z) (parent : Fin (T+N) ↪ Fin Z),
    let arena := (Fin.castAddEmb 7).trans outer
    let external := (Fin.natAddEmb L).trans outer
    let header := parentMoveHeaders r fields cut
    (∀ l j, arena l ≠ parent j) →
    (∀ i, [parent (header i.2),arena (target i),external 4,external 5].Nodup) →
    let placed := fun j => embProg arena id (machine j)
    ∃ program : Pr R' Z Q prime U,
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun j : J => phaseChildPositions.choose (stage,phase,selectedPhaseIndex afterCopy j)
      (∀ j, p.cutoff < (scheduledChild prime p.node (child j)).width) →
      (∀ j, 4096*p.cutoff < 49*(nodeChildren5[(child j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p (child j)) →
      let W := p.stageWidth
      let M := prime^(p.w+1)
      let V := M^16*W
      let stock := 2*V+4
      let bill := fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (child j))+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
        3*stock+basisRate j*V+390
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan (fan.trans arena) x S →
        (∀ i : Fin 142081, cleanupWeight (S.L (arena (fan (i.castAdd 2)))) (S.R (arena (fan (i.castAdd 2)))) ≤ stock) →
        MoveControls p r fields cut count tmp buf (embStk parent S) →
        S.R (external 0) = binSyms M.size M → S.R (external 1) = binSyms W.size W →
        S.R (external 2) = binSyms 1 1 → S.R (external 3) = binSyms (p.w+1).size (p.w+1) →
        S.R (external 4) = [] → S.R (external 5) = [] → S.R (external 6) = binSyms p.root.width.size p.cutoff →
        (∀ l, (∀ i, fan i ≠ l) → S.L (arena l) = [] ∧ S.R (arena l) = []) →
        ∃ z F t, Exec placed program (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F t (((178*(selectedPhaseSchedule afterCopy).1.length*p.cells+
            (selectedPhaseSchedule afterCopy).1.length*(8*(S.R (external 6)).length+6)+2)+
            max 1 (selectedPhaseSchedule afterCopy).1.length*(300*p.cells))+
            ((List.ofFn (fun j => bill j+142081*(stock+14*V+19)+1)).sum+1)+4*L+1) ∧
          HelperFan (fan.trans arena) (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x) F ∧
          (∀ i : Fin 142081, cleanupWeight (F.L (arena (fan (i.castAdd 2)))) (F.R (arena (fan (i.castAdd 2)))) ≤ stock) ∧
          ∀ l, (∀ i, arena (fan i) ≠ l) → F.L l = S.L l ∧ F.R l = S.R l := by
  classical
  obtain ⟨states,build⟩ := preparedScalarPhase (U := U) (K := K) blocks stage phase afterCopy registers directory counters split source temp buffer unique sourceOff
  refine ⟨states,?_⟩
  intro Q enough
  obtain ⟨N,P,D,R,install⟩ := build enough
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  obtain ⟨dst,host,labels,closure,make⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  refine ⟨dst,host,labels,closure,?_⟩
  intro H worker ports owner share table J
  obtain ⟨L,fan,F,body,code,writer,location,target,setup,swaps,rate,basisRate,atHeader,privateTarget,offRecords,prepare⟩ := make
  refine ⟨L,fan,F,body,target,setup,swaps,rate,basisRate,?_⟩
  intro Z outer parentPorts arena external header apart regsOk placed
  obtain ⟨init,load⟩ := initializeWindowBanks placed outer parentPorts writer fan r fields cut count tmp buf target privateTarget apart regsOk
  obtain ⟨release,releaseRun⟩ := releaseWindowBank placed arena fan
  refine ⟨(init.seq (embProg arena id code)).seq release,?_⟩
  intro p pos rows label headers child active recurse W M V stock bill x u S live bounded parentReady modulus spectator unit atom ht hs cutWord empty
  let reset := parentMoveReset r fields cut count tmp buf
  have resetMap : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
      (registers 38) counters temp buffer).map caller = reset := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have resetND : reset.Nodup := resetMap ▸ unique.map caller.injective
  let parent := embStk parentPorts S
  let shared := embStk (fan.trans arena) S
  have separate {n m : ℕ} (j : Fin n) (k : Fin m) : k.natAdd n ≠ j.castAdd m := by
    intro eq
    have e := congrArg Fin.val eq
    change n+k.val = j.val at e
    omega
  let record := binSyms (A := prime) p.root.width.size p.cutoff
  obtain ⟨workerSeed,headerEq,onRecord,unused,stored,free,ctrl⟩ := windowWorkerSeed p r fields cut count tmp buf source bank parent parentReady
    resetND (by
      change payload ∉ reset
      rw [← resetMap]
      rintro h
      obtain ⟨i,mem,eq⟩ := List.mem_map.mp h
      exact sourceOff (caller.injective eq ▸ mem))
    payloadBank (fun k j => by
      fin_cases j <;> first | exact (bankOff k 0).symm | exact (bankOff k 1).symm |
        exact (bankOff k 2).symm | exact (bankOff k 38).symm | exact (headers k 1).symm |
        exact (headers k 2).symm | exact (headers k 3).symm | exact (headers k 6).symm)
    (fun k j => by fin_cases j <;> exact (separate _ k).symm)
  let extra := fun i : Fin (B+H) => ∃ k, (place (header k)).natAdd B = i
  obtain ⟨prepared,image,view,write,contents,matching,sweep⟩ := prepare p pos rows label headers active recurse
    record (fun _ => blank) 0 (fun _ => 0) workerSeed shared stored free ctrl
  have matchImage := matching extra onRecord rfl unused
  have compatible l (off : ∀ h, fan h ≠ l) := matchImage l off
  have away l (off : ∀ i, target i ≠ l) : ∀ j k, extra k → location j k ≠ l := by
    rintro j _ ⟨h,rfl⟩ eq
    exact off (j,h) ((atHeader (j,h)).trans eq)
  have blank i := (compatible _ (privateTarget i)).2.2
    ⟨i.1,_,⟨i.2,rfl⟩,(atHeader i).symm⟩ (offRecords i)
  have values i : prepared.R (target i) = S.R (parentPorts (header i.2)) := by
    rw [contents]
    change (workerSeed.R ((place (header i.2)).natAdd B)) = _
    exact headerEq i.2
  obtain ⟨v,D,m,exec,user,paid,privateView,frame⟩ := load p image prepared write
    (fun l off => ⟨(compatible l off).1,fun miss => (compatible l off).2.1 (away l miss)⟩)
    blank u S parentReady values modulus spectator unit atom ht hs cutWord empty
  have same h := frame (arena (fan h)) (fun l off => arena.injective.ne (off h).symm)
  have represented : HelperFan fan x (embStk arena D) := by
    intro h z
    simpa only [embStk,Function.comp_apply,Function.Embedding.trans_apply,(same h).1,(same h).2] using live h z
  obtain ⟨q,E,t,run,sameUser,cost,out,stockOut⟩ := sweep x (embDn arena v) (embStk arena D) represented privateView
    (fun i => by simpa only [embStk,Function.comp_apply,(same (i.castAdd 2)).1,(same (i.castAdd 2)).2] using bounded i)
  obtain ⟨z,G,executed,_,zu,projection,held⟩ := exec_emb (body' := placed) (ι := id) arena.injective
    (fun _ => rfl) run v rfl D rfl
  subst E
  have outside l (away : ∀ i, arena i ≠ l) : G.L l = S.L l ∧ G.R l = S.R l := by
    obtain ⟨hl,hr⟩ := held l away
    obtain ⟨ll,rr⟩ := frame l (fun i _ => away i)
    exact ⟨hl.trans ll,hr.trans rr⟩
  obtain ⟨last,final,n,finish,sameLast,total,kept,off⟩ := releaseRun z S G _ _
    (paid.seq (CleanupBound.place arena held cost)) empty outside
  refine ⟨last,final,_,(exec.seq executed).seq finish,sameLast.trans (zu.trans (sameUser.trans user)),total,?_,?_,off⟩
  · intro h z
    obtain ⟨l,r⟩ := kept h
    simpa only [embStk,Function.comp_apply,Function.Embedding.trans_apply,l,r] using out h z
  · intro i
    rw [(kept (i.castAdd 2)).1,(kept (i.castAdd 2)).2]
    exact stockOut i

end IntegerMultBounds.MathlibTM2.M6.BitNode
