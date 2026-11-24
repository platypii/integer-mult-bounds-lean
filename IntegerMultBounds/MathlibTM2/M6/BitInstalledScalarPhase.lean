module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledScalarBlock
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout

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
  obtain ⟨N,fan,bank,atOwner,_,prepare,apart⟩ := copyWindowBanks (fun j => H j+2) full
  let host := fun g : (j : J) × P j => embProg (bank g.1) (Sigma.mk g.1) (worker g.1 g.2)
  let placed := fun j => embProg (bank j) (Sigma.mk j) (window j)
  refine ⟨N,fan,_,host,(List.finRange _).foldr (fun j tail => (placed j).seq tail) (.act .done),bank,?_⟩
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
      (code : Pr R' L Q prime U) (setup swaps rate basisRate : J → ℕ),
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
        ∃ prepared : Stacks L prime, embStk fan prepared = shared ∧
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
  obtain ⟨G,full,F,machine,program,bank',prepare⟩ := sharedScalarPhase stage phase afterCopy L fan (fun _ => Label) body code
  refine ⟨G,full,F,machine,program,setup,swaps,rate,basisRate,?_⟩
  intro p pos rows label headers child active recurse valid W M inst ready clean V stock bill record dest q initial seed shared words vacant controls
  choose ra rb pa pb ab fa fb seedWindow using layout
  choose window view before after _ _ using fun j => seedWindow j (p.w+1) W seed
  let localSeed j := embStk (Fin.castAddEmb 2) (window j)
  obtain ⟨prepared,sharedView,_,_,sweep⟩ := prepare localSeed shared
  refine ⟨prepared,sharedView,sweep (p.w+1) W bill ?_⟩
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

end IntegerMultBounds.MathlibTM2.M6.BitNode
