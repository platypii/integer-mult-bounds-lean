module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopyConversion
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledOwnerMoves
public import IntegerMultBounds.MathlibTM2.M6.BitWideNodeEndpoint
public import IntegerMultBounds.MathlibTM2.M6.BitCommonRowReturn
public import IntegerMultBounds.MathlibTM2.M6.BitWideHeaderBranch
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedNodeNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

theorem installedWideNode {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (minLocal minLeaf : ℝ),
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
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (stopCode : Prog) (stopProcedures : P → Prog),
    ∀ (host : Label → Prog) (wide : Prog),
    host none = recursiveBandDispatch (moveComparePorts.trans regs) wide stopCode →
    (∀ f, host (some (.inl f)) = stopProcedures f) →
    ∃ (H : ℕ) (F : Type) (fan out : Fin (142081+2) ↪ Fin H)
      (minWide : ℝ), ∀ {B : ℕ} (incoming : Fin (142081+2) ↪ Fin B) (headers : Fin 12 → Fin B),
      let size := H+(12+(80+273))
      let work := Fin.castAddEmb (12+(80+273)) (n := H)
      let callerBank := Fin.castAddEmb size (n := B)
      let privateBank := Fin.natAddEmb B (m := size)
      ∃ place : Fin size ↪ Fin (B+size), (∀ i, place (work (fan i)) = callerBank (incoming i)) ∧
      (∀ i : Fin 142081, place (work (out (i.castAdd 2))) = privateBank (work (out (i.castAdd 2)))) ∧
      (∀ j : Fin 2, place (work (out (j.natAdd 142081))) = callerBank (incoming (j.natAdd 142081))) ∧
      ∀ {L : Type} (label : Option F → L),
      let extend := Fin.castAddEmb ((142081+2)+2) (n := B+size)
      let resultBank := Fin.natAddEmb (B+size) (m := (142081+2)+2)
      let result := (Fin.castAddEmb 2 (n := 142081+2)).trans resultBank
      let Proc := Pr L ((B+size)+((142081+2)+2)) Q prime U
      ∀ cmp : Fin 10 ↪ Fin (B+size),
      ∃ (branch : Proc) (procedures : Option F → Proc), ∀ outer : L → Proc,
        (∀ f, outer (label f) = procedures f) →
        ∀ D R : ℝ, max minLocal minWide ≤ D → minLeaf ≤ R →
    RecursiveRowClosure
      (ScheduledMoveEntry host split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs))
      (ScheduledMoveRun host wide split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs)) blocks D R ∧
      ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) →
        (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) → 64*p.cutoff < 49*(p.w+1) →
        (∀ i : Fin nodeChildren5.length, 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) → ScheduledChildCall (ScheduledMoveEntry host split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs)) D R p i) →
        let fuel := p.depth-(p.path.length+1)
        HeaderRowRun outer branch ((incoming.trans callerBank).trans extend) result
          (extend ∘ callerBank ∘ headers) (cmp.trans extend) (fun j => B ≤ j.val) p
          (⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊+
            ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i)) := by
  obtain ⟨states,build⟩ := installedWideStages (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  let need := max states (max wideNodeStates (max (q+q) (max rowSwapBlock.states columnCapacity)))
  refine ⟨max need ((fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)),?_⟩
  intro Q capacity
  have room : need ≤ Q := (le_max_left ..).trans capacity
  have rest := (le_max_right ..).trans (show need ≤ Q from room)
  have caps := (le_max_right ..).trans rest
  have sc := (le_max_right ..).trans caps
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build ((le_max_left ..).trans room)
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro caller regs fields count bank payload tmp buf r cut Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts
  obtain ⟨dst,stopCode,stopProcedures,table⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts ((le_max_left ..).trans caps)
    ((le_max_left ..).trans sc) ((le_max_right ..).trans sc)
  refine ⟨dst,stopCode,stopProcedures,?_⟩
  intro host wide entryInstalled stopsInstalled
  have rates := table host wide entryInstalled stopsInstalled
  obtain ⟨_,idle,active⟩ := rates minLocal minLeaf (le_refl _) (le_refl _)
  obtain ⟨H,fan,parent,src,F,machine,program,cost,⟨C,bound⟩,fs,ps,fp,run⟩ :=
    preparedWideNode blocks registers directory counters split source temp buffer minLocal minLeaf dst host active idle
      ((le_max_left ..).trans rest) unique sourceOff bankOff payloadBank
  obtain ⟨code,pack⟩ := packedWideNodeFromControls machine program fan parent src fp fs ps r fields cut count tmp buf
  let place := SweepFile.Exit.chart 0 H
  have nd : (parentMoveReset r fields cut count tmp buf).Nodup := by
    have mapped : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
        (registers 38) counters temp buffer).map caller = parentMoveReset r fields cut count tmp buf := by
      simp only [parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
      rfl
    exact mapped ▸ unique.map caller.injective
  obtain ⟨worker,entry,enter⟩ := runWideRecord (fun f => embProg place id (machine f)) code
    (fan.trans place) (returnedFan fan) (parent.trans place) (src.trans place)
    (fun i j => place.injective.ne (fp i j)) (fun i j => place.injective.ne (fs i j))
    (fun i j => place.injective.ne (ps i j)) r fields cut count tmp buf nd distinct ((le_max_right ..).trans capacity)
  refine ⟨_,F,fan.trans place,returnedFan fan,max 0 C+(((133*142080+65+142)+entry+(142081*14+44)+21 : ℕ) : ℝ)+1,?_⟩
  intro B incoming headers size work callerBank privateBank
  obtain ⟨loc,shared,privateAt,save,compile⟩ := wideHeaderBranch (U := U) (Q := Q) (fan.trans place) (returnedFan fan) incoming headers
  refine ⟨loc,shared,?_,?_,?_⟩
  · intro i
    apply privateAt
    intro j eq
    have h := work.injective eq
    rw [returnedFan_owner] at h
    exact nomatch (Fintype.equivFin _).injective h
  · intro j
    rw [returnedFan_counter]
    exact shared _
  intro L label extend resultBank result Proc cmp
  let proc : Option F := none
  let core : Option F → Pr (Option F) (B+size) Q prime U
    | none => embProg loc some worker
    | some f => embProg loc some (embProg work id (embProg place id (machine f)))
  let call := (stateMapProg id id Empty.elim save).seq (.call proc)
  obtain ⟨branch,finish⟩ := HeaderRowRun.commonReturn core call (incoming.trans callerBank)
    (((returnedFan fan).trans work).trans loc) (callerBank ∘ headers) cmp (Set.range privateBank) label
  have load := compile core proc
  refine ⟨branch,fun f => embProg extend label (core f),?_⟩
  intro outer installed D R enough leafRoom
  obtain ⟨localRoom,wideRoom⟩ := max_le_iff.mp enough
  refine ⟨(rates D R localRoom leafRoom).1,?_⟩
  intro p pos rows align off wide children fuel
  let childSum := ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i)
  let price := entry*p.cells+(cost p+childSum+(142081*(10*p.cells+10)+1))+2
  have limit := wideRecordPrice_le p ((133*142080+65+142)+entry+(142081*14+44)) (cost p) childSum C D (bound p) wideRoom
  have loaded := load p price
  suffices call : _ by
    have branchRun := finish outer installed p _ (loaded call cmp)
    intro x u S vacant rows words clock cutWord clear
    obtain ⟨z,F,n,exec,same,paid,out⟩ := branchRun x u S (by
      intro j hj
      apply vacant
      rcases hj with ⟨k,⟨i,rfl⟩,rfl⟩ | ⟨i,rfl⟩
      · change B ≤ B+i.val
        omega
      · change B ≤ (B+size)+i.val
        omega) rows words clock cutWord clear
    refine ⟨z,F,n,exec,same,fun js nd => ?_,out⟩
    have charge := paid js nd
    dsimp only [price] at charge
    simp only [Nat.add_mul] at limit
    have positive : 0 < p.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
      (Nat.mul_pos p.idlePositive (by decide))
    have sizeBound : p.cells.size ≤ p.cells := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  intro x u S words saved vacant fresh
  apply callPlacedRows (label := some) loc ((returnedFan fan).trans work) (fun _ => rfl) rfl u S _ (packedChildOutput (p.w+1) p.cells x)
  apply enter p (cost p+childSum+(142081*(10*p.cells+10)+1)) (packedChildOutput (p.w+1) p.cells) ?_ x
    (embDn loc u) (embStk loc S) (words.next loc _ (fun _ => rfl) (fun _ => rfl)) saved vacant fresh
  intro x u S words ready loaded free
  let time := fun i : ℕ => if h : i < nodeChildren5.length then
    cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node ⟨i,h⟩) else 0
  have exec := run D R localRoom leafRoom p pos rows align off wide (fun _ _ _ _ above => children _ above) (fun _ _ above => children _ above)
  have result := pack p _ ready _ exec
  have bill : (nodeProgram.map (wideChildBill time)).sum =
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i) := by
    rw [wideChildBill_sum]
    exact Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)
  dsimp only [childSum]
  rw [← bill]
  exact result x u S words (wideWorkerSeed_loaded fan parent src p S loaded free)

private theorem outsidePrefix {b t : ℕ} (base : Fin b ↪ Fin t) (index : ∀ i, (base i).val = i.val) :
    (fun j => j ∉ Set.range base) = (fun j => b ≤ j.val) := by
  funext j
  apply propext
  constructor
  · intro off
    by_contra! lt
    exact off ⟨⟨j.val,lt⟩,Fin.ext (index _)⟩
  · rintro ge ⟨i,rfl⟩
    exact Nat.not_le_of_gt i.isLt ((index i) ▸ ge)

/-- The wide branch pays for its node and all scheduled calls before dispatch overhead. -/
noncomputable def wideRowBudget (D R : ℝ) (p : CutoffNodeInput) : ℕ :=
  ⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊ +
    ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
      (scheduledChild prime p.node i)

/-- Both branches of this dispatcher return the same packed rows at one tree rate.
Width induction reduces the remaining installation obligation to the wide branch. -/
theorem installedRecursiveRows {U K : Type} {T B : ℕ} (blocks : ℕ)
    (inputFan : Fin (142081+2) ↪ Fin B) (inputFields : Fin 12 → Fin B) (compare : Fin 10 ↪ Fin B)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type),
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
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (stopCode : Prog) (stopProcedures : P → Prog),
    ∀ (host : Label → Prog) (wide : Prog),
    host none = recursiveBandDispatch (moveComparePorts.trans regs) wide stopCode →
    (∀ f, host (some (.inl f)) = stopProcedures f) →
    ∃ (Z : ℕ) (W J : Type) (base : Fin B ↪ Fin Z) (out : Fin (142081+2) ↪ Fin Z) (D R : ℝ)
      (archive : Fin 8 ↪ Fin Z), (∀ i j, base i ≠ out j) ∧ (∀ i, base i ∉ frameSlots archive) ∧
      (∀ i, out i ∉ frameSlots archive) ∧
      ∀ {A : Type} (wideLabel : W → A) (bandLabel : J → A),
      let Proc := Pr A Z Q prime U
      ∃ (branch stop : Proc) (wideBody : W → Proc) (bandBody : J → Proc),
      ∀ (outer : A → Proc) (entry : A), outer entry = recursiveBandDispatch (compare.trans base) branch stop →
      (∀ f, outer (wideLabel f) = wideBody f) → (∀ j, outer (bandLabel j) = bandBody j) →
      let valid := fun p : CutoffNodeInput => p.root.Positive ∧ 142080^(p.depth+1) ∣ p.root.rows ∧
        p.root.beforeH = blocks*prime^(64*p.root.width) ∧ p.cutoff < p.node.width
      let rows := fun code => HeaderRowRun outer code (inputFan.trans base) out (base ∘ inputFields)
        (compare.trans base) (fun j => j ∉ Set.range base)
      let actual := rows (.call entry)
      let inner := fun code => ScheduledMoveRun host code split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs)
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let price := fun p : CutoffNodeInput => cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node
      (∀ p, valid p → ∀ lam : ℝ, M8.Machine.BudgetBound.tau ≤ lam → 1-Layer.SelectedMoments.bitSaving < lam →
        (price p : ℝ) ≤
          (2*D/(1-((42 : ℝ)/64)^(lam-(1-Layer.SelectedMoments.bitSaving)))*(p.node.width : ℝ)^lam+
            R*(p.node.width : ℝ)^(1-Layer.SelectedMoments.bitSaving)*
              (p.cutoff : ℝ)^(1-(1-Layer.SelectedMoments.bitSaving)))*volume prime p.node) ∧
      (∀ p, valid p → 49*(42*(p.w+1)) ≤ 4096*p.cutoff → actual p (price p)) ∧
      ((∀ p, valid p → 64*p.cutoff < 49*(p.w+1) →
        rows branch p (wideRowBudget D R p) → inner wide p (wideRowBudget D R p)) →
        ∀ p, valid p → actual p (price p) ∧ inner (.call none) p (price p)) := by
  obtain ⟨q,build⟩ := installedWideNode (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  obtain ⟨s,first⟩ := firstBandCommonRows (U := U) (T := B) blocks
  refine ⟨max q s,?_⟩
  intro Q room
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build ((le_max_left ..).trans room)
  obtain ⟨M,J,bandLocal,bandLeaf,band⟩ := first ((le_max_right ..).trans room)
  refine ⟨N,P,?_⟩
  intro caller regs fields count bank payload tmp buf r cut Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts
  obtain ⟨dst,stopCode,stopProcedures,table⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts
  refine ⟨dst,stopCode,stopProcedures,?_⟩
  intro host wide entryInstalled stopsInstalled
  obtain ⟨H,F,fan,ret,minWide,join⟩ := table host wide entryInstalled stopsInstalled
  let front := Fin.castAddEmb M (n := B)
  let size := H+(12+(80+273))
  let work := Fin.castAddEmb size (n := B+M)
  let ext := Fin.castAddEmb ((142081+2)+2) (n := (B+M)+size)
  let out := (Fin.castAddEmb 2 (n := 142081+2)).trans (Fin.natAddEmb ((B+M)+size))
  let base := (front.trans work).trans ext
  obtain ⟨loc,_,_,_,make⟩ := join (inputFan.trans front) (front ∘ inputFields)
  obtain ⟨body,compile⟩ := band inputFan inputFields (compare.trans front) size
  let D := max (max minLocal minWide) (max 1 bandLocal)
  let R := max (max minLeaf bandLeaf) 0
  let archive := (((Fin.castLEEmb (by decide : 8 ≤ 12+(80+273))).trans
    (Fin.natAddEmb H)).trans (Fin.natAddEmb (B+M))).trans ext
  refine ⟨_,Option F,J,base,out,D,R,archive,?_,?_,?_,?_⟩
  · intro i j eq
    have h := congrArg Fin.val eq
    change i.val = (B+M+size)+j.val at h
    omega
  · intro i mem
    obtain ⟨j,eq⟩ := (mem_frameSlots ..).mp mem
    have h := congrArg Fin.val eq
    change B+M+(H+j.val) = i.val at h
    omega
  · intro i mem
    obtain ⟨j,eq⟩ := (mem_frameSlots ..).mp mem
    have h := congrArg Fin.val eq
    change B+M+(H+j.val) = (B+M+size)+i.val at h
    dsimp [size] at h
    omega
  intro A wideLabel bandLabel Proc
  obtain ⟨stop,stopping⟩ := compile bandLabel
  obtain ⟨branch,procedures,run⟩ := make wideLabel ((compare.trans front).trans work)
  refine ⟨branch,stop,procedures,
    fun f => embProg ext bandLabel (body f),?_⟩
  intro outer entry dispatch wideInstalled bandInstalled
  obtain ⟨closeInner,step⟩ := run outer wideInstalled D R (le_max_left ..) ((le_max_left ..).trans (le_max_left ..))
  intro valid rows actual inner off price
  dsimp only [actual,rows]
  rw [outsidePrefix base (fun _ => rfl)]
  let runs := fun code => HeaderRowRun outer code (inputFan.trans base) out (base ∘ inputFields)
    (compare.trans base) (fun j => B ≤ j.val)
  have baseRun (p : CutoffNodeInput) (ok : valid p) (fits : 49*(p.w+1) ≤ 64*p.cutoff) :
      runs stop p (cutoffTreeBudget (D-1) R p.cutoff (p.depth-p.path.length) p.node) := by
    intro x u S empty rows words clock cutoff clear
    obtain ⟨z,G,n,h,user,paid,y,rowsOut,effect⟩ := stopping outer bandInstalled p ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 fits
      x u S empty rows words clock cutoff clear
    refine ⟨z,G,n,h,user,fun js nd => ?_,y,rowsOut,effect⟩
    have hd : bandLocal ≤ D := (le_max_right ..).trans (le_max_right ..)
    exact (paid js nd).trans (Nat.add_le_add_left ((treeLocal_mono (sub_le_sub_right hd 1) bandLeaf _ _ _).trans
      (cutoffTreeBudget_leaf_mono _ (show bandLeaf ≤ R from (le_max_right ..).trans (le_max_left ..)) _ _ _)) _)
  have wideRun (p : CutoffNodeInput) (ok : valid p) (large : 64*p.cutoff < 49*(p.w+1))
      (children : ∀ i : Fin nodeChildren5.length, 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) → ScheduledChildCall (inner (.call none)) D R p i) :
      runs branch p (⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊+
        ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)) := by
    intro x u S empty rows words clock cutoff clear
    apply step p ok.1 ok.2.1 ok.2.2.1 off large children x u S
      (fun j hj => empty j (by change B+M ≤ j.val at hj; omega)) rows words clock cutoff clear
  have roomD : 1 ≤ D := (le_max_left ..).trans (le_max_right ..)
  have dispatchAt (p : CutoffNodeInput) (ok : valid p) := headerRowDispatchAt outer entry (inputFan.trans base)
    out (base ∘ inputFields) (compare.trans base) (fun _ S => ∀ j : Fin (((B+M)+size)+((142081+2)+2)), B ≤ j.val → S.L j = [] ∧ S.R j = [])
    branch stop dispatch D R roomD p ok.2.2.2 (baseRun p ok)
  refine ⟨fun p ok lam exponent gap => cutoffNodeBudget_closed p ok.2.2.2 ok.2.1 D R lam
    (zero_le_one.trans roomD) (le_max_right ..) exponent gap,?_⟩
  constructor
  · intro p ok fits
    apply dispatchAt p ok
    intro large
    apply wideRun p ok large
    intro i above
    have limit := Nat.mul_le_mul_right (p.w+1) (nodeChildren5_le i)
    omega
  · intro link
    have innerCalls : ∀ p, valid p → inner (.call none) p (price p) := by
      apply closeInner
      intro p ok large children
      exact link p ok large (wideRun p ok large (fun i _ => children i))
    intro p ok
    refine ⟨?_,innerCalls p ok⟩
    apply dispatchAt p ok
    intro large
    apply wideRun p ok large
    intro i _ c node root depth path cut active
    have validChild : valid c := ⟨root ▸ ok.1,by simpa only [root,depth] using ok.2.1,root ▸ ok.2.2.1,active⟩
    simpa only [price,cut,depth,path,List.length_append,List.length_singleton,node] using innerCalls c validChild

abbrev rowT := 57+(intervalSplitTapes+1)
abbrev rowSmall := Fin.castAddEmb (intervalSplitTapes+1) (n := 57)
abbrev rowRegisters := (Fin.castLEEmb (by decide : 39 ≤ 57)).trans rowSmall
abbrev rowDirectory := ((Fin.natAddEmb 39 (m := 6)).trans (Fin.castLEEmb (by decide : 45 ≤ 57))).trans rowSmall
abbrev rowCounters := ((Fin.natAddEmb 45 (m := 9)).trans (Fin.castLEEmb (by decide : 54 ≤ 57))).trans rowSmall
abbrev rowSplit := Fin.natAddEmb 57 (m := intervalSplitTapes+1)
abbrev rowSource := rowSmall 56
abbrev rowTemp := rowSmall 54
abbrev rowBuffer := rowSmall 55

abbrev rowFan := (withHelperPort (intervalOwners 142080)).trans rowSplit
abbrev rowHeaders := moveSeedHeaders ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
  rowDirectory (rowRegisters 38)
abbrev rowCompare := moveComparePorts.trans rowRegisters

abbrev rowParentHeaders := parentMoveHeaders ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
  rowDirectory (rowRegisters 38)

/-- Snapshot the eight parent words before the splitter overwrites the row registers. -/
def RowHeaderSnapshot {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (base : Fin rowT ↪ Fin T) (ports : Fin 8 ↪ Fin T) : Prop :=
  ∀ u S, (∀ i, S.R (ports i) = []) → S.R (base rowTemp) = [] → S.R (base rowBuffer) = [] →
    ∃ v R n, Exec host code (mk u S) n (mk v {S with R := R}) ∧ v.user = u.user ∧
      CleanupBound S {S with R := R} n (seedLoadBill (fun i => S.R (base (rowParentHeaders i)))) ∧
      (∀ i, R (ports i) = S.R (base (rowParentHeaders i))) ∧
      ∀ j, j ∉ frameSlots ports → R j = S.R j

private theorem rowHeaderSnapshotCode {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (ports : Fin 8 ↪ Fin T)
    (outside : ∀ i, base i ∉ frameSlots ports) :
    ∃ code, RowHeaderSnapshot host code base ports := by
  have apart i j : ports i ≠ base j := fun eq => outside j ((mem_frameSlots ..).2 ⟨i,eq⟩)
  have scratch : ∀ i, rowParentHeaders i ≠ rowTemp ∧ rowParentHeaders i ≠ rowBuffer := by decide
  have regs i : [base (rowParentHeaders i),ports i,base rowTemp,base rowBuffer].Nodup := by
    simp [apart,(apart i _).symm,base.injective.ne (scratch i).1,base.injective.ne (scratch i).2,
      base.injective.ne (show rowTemp ≠ rowBuffer by decide)]
  obtain ⟨code,run⟩ := installChildSeed host ports (Function.Embedding.refl _) (base ∘ rowParentHeaders)
    (base rowTemp) (base rowBuffer) (fun i j => apart i _) regs
  refine ⟨code,?_⟩
  intro u S vacant ht hb
  let seed : Stacks 8 prime := ⟨[],[],fun _ => [],fun i => S.R (base (rowParentHeaders i))⟩
  obtain ⟨v,R,n,exec,user,cost,words,off⟩ := run seed u S (fun _ => rfl) vacant ht hb
  exact ⟨v,R,n,exec,user,cost,fun i => words i (fun h => False.elim (h i rfl)),
    fun j hj => off j (fun i eq => hj ((mem_frameSlots ..).2 ⟨i,eq⟩))⟩

/-- The merge writes the transposed word to the caller's payload tape and
uses the splitter's two inner counters alongside the child's returned rows. -/
def rowMergeSaved : Fin 3 ↪ Fin rowT :=
  ⟨![rowSource,rowSplit (moveReturnPorts 1),rowSplit (moveReturnPorts 2)],by decide⟩

def rowMergeBank {T : ℕ} (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T)
    (apart : ∀ i j, base i ≠ out j) :=
  returnedMergeBank (rowMergeSaved.trans base) (childReturnFan out) (fun i j => apart _ _)

theorem rowMergeBank_off_archive {T : ℕ} (base : Fin rowT ↪ Fin T)
    (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j) (archive : Fin 8 ↪ Fin T)
    (baseOff : ∀ i, base i ∉ frameSlots archive) (outOff : ∀ j, out j ∉ frameSlots archive) :
    ∀ j, rowMergeBank base out apart j ∉ frameSlots archive := by
  apply Fin.addCases
  · apply Fin.addCases
    · apply Fin.addCases
      · intro i
        simpa [rowMergeBank,returnedMergeBank] using baseOff (rowMergeSaved 0)
      · intro i
        simpa only [rowMergeBank,returnedMergeBank,Function.Embedding.coeFn_mk,
          Fin.addCases_left,Fin.addCases_right,childReturnFan_owner] using outOff (i.castSucc.castAdd 2)
    · intro i
      simpa [rowMergeBank,returnedMergeBank] using baseOff (rowMergeSaved i.succ)
  · intro i
    simpa only [rowMergeBank,returnedMergeBank,Function.Embedding.coeFn_mk,
      Fin.addCases_right,childReturnFan_control] using outOff (i.natAdd 142081)

/-- The same caller-visible tapes and blank workspace at each recursive entry. -/
abbrev MoveRowRun {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (code : Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) :=
  HeaderRowRun host code (rowFan.trans base) out (base ∘ rowHeaders)
    (rowCompare.trans base) (fun j => j ∉ Set.range base)

/-- Split a parent word, enter the framed row dispatcher and merge its rows on
the same physical machine. The archived words survive all three phases. -/
private theorem scheduledRowMoveFromArchive {U P : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (i : Fin nodeChildren5.length)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    let regs := rowRegisters.trans base
    let fields := base ∘ rowDirectory
    let count := rowCounters.trans base
    let bank := rowSplit.trans base
    let payload := base rowSource
    let tmp := base rowTemp
    let buf := base rowBuffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ code : Pr P T Q prime U,
      ∀ (p c : CutoffNodeInput) (child : c.node = scheduledChild prime p.node i),
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks T prime),
      RecordPayload payload (fun _ => blank) 0 x S →
      (∀ j, S.L (bank j) = []) → (∀ j, S.R (bank j) = []) →
      S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
      (∀ j, S.R (count j) = []) → (S.R (r 0)).length = p.w →
      S.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)) →
      S.R (r 2) = (Routines.hdr p.node 4).map bitSymbol →
      (∀ j : Fin 38, 3 ≤ j.val → S.R (r j) = []) →
      (∀ j, j ≠ 3 → j ≠ 4 → S.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol) →
      S.R cut = binSyms c.root.width.size c.cutoff →
      let record := packedDescriptor c.node.width (CopyChildLayout.spectators c.node)
      let mass : volume prime record = p.cells := by
        rw [← scheduledChildVolume p i, ← child]
        simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
        ring
      (∀ j, j ∉ Set.range base → j ∉ frameSlots ports → S.L j = [] ∧ S.R j = []) →
      ∀ price, MoveRowRun host entry base out c price →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+4*(frameSlots ports).length+1+(prime+8)*
          ((frameSlots ports).map (fun j => (S.L j).length+(S.R j).length+2)).sum+
          2000000000*p.cells+3*cleanupWeight (S.L payload) (S.R payload)) ∧
        RecordPayload payload (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        (F.L payload).length+(F.R payload).length ≤ 298*p.cells ∧
        ∀ j ∈ frameSlots ports, F.L j = S.L j ∧ F.R j = S.R j := by
  intro regs fields count bank payload tmp buf r cut
  let r₀ := Fin.castLEEmb (by decide : 38 ≤ 57)
  let f₀ := (Fin.natAddEmb 39 (m := 6)).trans (Fin.castLEEmb (by decide : 45 ≤ 57))
  let c₀ := (Fin.natAddEmb 45 (m := 9)).trans (Fin.castLEEmb (by decide : 54 ≤ 57))
  let embed := rowSmall.trans base
  have away (i j) : bank i ≠ embed j := by
    apply base.injective.ne
    intro eq
    have h := congrArg Fin.val eq
    change 57+i.val = j.val at h
    omega
  obtain ⟨prep,merge,run⟩ := scheduledMoveSplit (U := U) regs fields count bank payload tmp buf
    out (rowMergeSaved.trans base) (fun _ _ => apart _ _) i
    (fun j k => embed.injective.ne ((show ∀ j k, f₀ j ≠ r₀ k by decide) j k))
    (fun k => embed.injective.ne ((show ∀ k : Fin 39, c₀ 2 ≠ k.castLE (by decide : 39 ≤ 57) by decide) k))
    (fun j => embed.injective.ne ((show ∀ j, f₀ j ≠ c₀ 2 by decide) j))
    (fun j k => away j _) (fun j => away j _) (fun j => away j _) (fun j => away j _)
    (embed.injective.ne (by decide : (54 : Fin 57) ≠ 55))
    (fun k => ⟨embed.injective.ne ((show ∀ k : Fin 39, (54 : Fin 57) ≠ k.castLE (by decide) by decide) k),
      embed.injective.ne ((show ∀ k : Fin 39, (55 : Fin 57) ≠ k.castLE (by decide) by decide) k)⟩)
    (embed.injective.ne (by decide : (54 : Fin 57) ≠ c₀ 2)) (embed.injective.ne (by decide : (55 : Fin 57) ≠ c₀ 2))
    (embed.injective.ne (by decide : (56 : Fin 57) ≠ c₀ 2))
    (fun k => embed.injective.ne ((show ∀ k : Fin 39, (56 : Fin 57) ≠ k.castLE (by decide) by decide) k))
    ((show ([56,54,c₀ 0] : List (Fin 57)).Nodup by decide).map embed.injective)
    ((show ([rowSource,rowTemp,rowSplit (Fin.succ 0)] : List (Fin rowT)).Nodup by decide).map base.injective)
    capacity
  refine ⟨((stateMapProg id id Empty.elim prep).seq framed).seq (stateMapProg id id Empty.elim merge),?_⟩
  intro p c child x u S data left free tl tr br empty clock radix middle fresh inherited cutoff record mass vacant price worker
  have headers : moveSeedHeaders r fields cut = base ∘ rowHeaders := by funext j; fin_cases j <;> rfl
  have headerOff k j : bank k ≠ moveSeedHeaders r fields cut j := by
    rw [headers]
    change bank k ≠ base (rowHeaders j)
    fin_cases j <;> apply away
  have stock j : cleanupWeight (S.L ((rowMergeSaved.trans base) j)) (S.R ((rowMergeSaved.trans base) j))
      ≤ cleanupWeight (S.L payload) (S.R payload) := by
    have small k : cleanupWeight (S.L (bank k)) (S.R (bank k)) ≤ cleanupWeight (S.L payload) (S.R payload) := by
      simp [cleanupWeight,left,free]
    fin_cases j <;> first | exact le_rfl | exact small _
  have split := (run host entry p c child x u S data left free tl tr br empty clock radix middle fresh
    inherited cutoff headerOff (fun j => j ∉ Set.range base)
    (fun j hj => ⟨fun k eq => hj ⟨_,eq⟩,fun eq => hj ⟨_,eq.symm⟩,fun k eq => hj ⟨_,eq.symm⟩⟩)
    _ stock price).2.1 ports framed chain
  obtain ⟨z,F,n,exec,user,cost,result,size,restored⟩ := split
    (fun j mem ⟨k,eq⟩ => baseOff k (eq ▸ mem)) outOff
    (fun j => headers ▸ baseOff _) vacant (by
      rw [headers]
      intro rows a D ready
      exact worker rows a D ready.1)
  exact ⟨z,F,n,exec,user,cost,result,size,fun j mem => restored j mem
    (fun k eq => rowMergeBank_off_archive base out apart ports baseOff outOff k (eq ▸ mem))⟩

/-- Entry with occupied private tapes. The dispatcher suspends exactly those
tapes and restores both stacks after returning its output rows. -/
def FramedMoveRowRun {P U : Type} {T Q k : ℕ} (host : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T)
    (ports : Fin k ↪ Fin T) (p : CutoffNodeInput) (price : ℕ) : Prop :=
  let slots := frameSlots ports
  ∀ (x : Fin 142081 → Fin p.cells → ZMod 2) u S,
    (∀ j, j ∉ Set.range base → j ∉ slots → S.L j = [] ∧ S.R j = []) →
    ParentStageWords (fun i => base (rowFan (i.castAdd 2))) (rowFan.trans base) p.cells x S →
    (∀ j, S.R (base (rowHeaders j)) = nodeSeedWords p j) →
    (S.R (base (rowCompare 0))).length = p.w →
    S.R (base (rowCompare 1)) = binSyms p.root.width.size p.cutoff →
    (∀ j : Fin 10, 2 ≤ j.val → S.R (base (rowCompare j)) = []) →
    ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+4*slots.length+1+
        (prime+8)*(slots.map (fun j => (S.L j).length+(S.R j).length+2)).sum) ∧
      (∃ y, ParentStageWords (fun i => out (i.castAdd 2)) out p.cells y F ∧
        packedChildOutput (p.w+1) p.cells x y) ∧
      ∀ j ∈ slots, F.L j = S.L j ∧ F.R j = S.R j

/-- Suspending the eight archived parent words fits the same linear header budget
up to the fixed stack-alphabet factor. -/
theorem archivedHeaderFrameCost {T H : ℕ} (ports : Fin 8 ↪ Fin H)
    (S : Stacks H prime) (parent : Stacks T prime) (headers : Fin 8 → Fin T)
    (cells : ℕ) (left : ∀ i, S.L (ports i) = [])
    (words : ∀ i, S.R (ports i) = parent.R (headers i))
    (bill : 2*seedLoadBill (fun i => parent.R (headers i))+4*8+1 ≤ 600*cells) :
    4*(frameSlots ports).length+1+(prime+8)*((frameSlots ports).map
      (fun j => (S.L j).length+(S.R j).length+2)).sum ≤ (prime+8)*(600*cells) := by
  let size := fun i => (parent.R (headers i)).length
  have stock : (∑ i, (size i+2)) ≤ seedLoadBill (fun i => parent.R (headers i)) := by
    unfold seedLoadBill
    apply Nat.le_trans _ (Nat.le_add_right _ 1)
    apply Finset.sum_le_sum
    intro i _
    dsimp [size]
    omega
  have slots : ((frameSlots ports).map (fun j => (S.L j).length+(S.R j).length+2)).sum =
      ∑ i, (size i+2) := by
    rw [show ((frameSlots ports).map (fun j => (S.L j).length+(S.R j).length+2)).sum =
        ∑ i, ((S.L (ports i)).length+(S.R (ports i)).length+2) by
      simp only [frameSlots,List.map_reverse,List.sum_reverse,List.finRange,
        List.map_ofFn,List.sum_ofFn,Function.comp_apply]]
    simp only [left,words,List.length_nil,Nat.zero_add,size]
  rw [slots,show (frameSlots ports).length = 8 by simp [frameSlots]]
  have room : 33+(∑ i, (size i+2)) ≤ 600*cells := by omega
  have overhead : 33 ≤ (prime+8)*33 := by omega
  exact (Nat.add_le_add_right overhead _).trans
    ((Nat.mul_add ..).symm.le.trans (Nat.mul_le_mul_left _ room))


/-- Clear the old working headers and copy temporaries before reloading the
archived parent words. The payload lies outside this bank. -/
abbrev rowScratch := parentMoveScratch ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
  rowCounters rowTemp rowBuffer

def rowReloadSlots {T : ℕ} (base : Fin rowT ↪ Fin T) :=
  (List.ofFn rowParentHeaders ++ rowScratch).map base

private theorem rowReloadCode {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports) :
    ∃ code : Pr P T Q prime U, ∀ u (F S : Stacks T prime) n price,
      CleanupBound S F n price →
      (∀ j, F.R (ports j) = S.R (base (rowParentHeaders j))) →
      ∃ z G m, Exec host code (mk u F) m (mk z G) ∧ z.user = u.user ∧
        CleanupBound S G (n+m) (price+tapeCharge cleanupWeight (rowReloadSlots base) S+1+
          seedLoadBill (fun i => S.R (base (rowParentHeaders i)))) ∧
        (∀ i, G.L (base (rowParentHeaders i)) = [] ∧ G.R (base (rowParentHeaders i)) = S.R (base (rowParentHeaders i))) ∧
        (∀ j ∈ rowScratch, G.L (base j) = [] ∧ G.R (base j) = []) ∧
        G.L (base rowSource) = F.L (base rowSource) ∧ G.R (base rowSource) = F.R (base rowSource) := by
  let slots := rowReloadSlots base
  have nd : slots.Nodup := (show (List.ofFn rowParentHeaders ++ rowScratch).Nodup by decide).map base.injective
  let headers : Fin 8 ↪ Fin T := (⟨rowParentHeaders,by decide⟩ : Fin 8 ↪ Fin rowT).trans base
  have apart i j : base i ≠ ports j := fun eq => baseOff i ((mem_frameSlots ..).2 ⟨j,eq.symm⟩)
  have scratch : ∀ i, rowParentHeaders i ≠ rowTemp ∧ rowParentHeaders i ≠ rowBuffer := by decide
  have regs i : [ports i,headers i,base rowTemp,base rowBuffer].Nodup := by
    change [ports i,base (rowParentHeaders i),base rowTemp,base rowBuffer].Nodup
    simp [fun j => (apart j i).symm,base.injective.ne (scratch i).1,base.injective.ne (scratch i).2,
      base.injective.ne (show rowTemp ≠ rowBuffer by decide)]
  obtain ⟨load,copy⟩ := installChildSeed host headers (Function.Embedding.refl _) ports
    (base rowTemp) (base rowBuffer) (fun i j => apart _ _) regs
  refine ⟨(clearWorkTapes slots).seq load,?_⟩
  intro u F S n price cost words
  obtain ⟨v,same,erase⟩ := clearWorkTapes_exec host slots nd u F
  let D := {F with L := fun j => if j ∈ slots then [] else F.L j,
                   R := fun j => if j ∈ slots then [] else F.R j}
  have clean j (h : j ∈ slots) : D.L j = [] ∧ D.R j = [] := by simp [D,h]
  have paid := cleanupBound_clearBank slots nd cost (Nat.le_refl (tapeCharge cleanupWeight slots F+1))
    (F := D) clean (fun j => by by_cases h : j ∈ slots <;> simp [D,h])
  have mem i : headers i ∈ slots := List.mem_map_of_mem (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have tmp : base rowTemp ∈ slots := List.mem_map_of_mem (List.mem_append_right _ (by simp [rowScratch,parentMoveScratch]))
  have buf : base rowBuffer ∈ slots := List.mem_map_of_mem (List.mem_append_right _ (by simp [rowScratch,parentMoveScratch]))
  have off i : ports i ∉ slots := by
    intro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    exact apart j i eq
  have payload : base rowSource ∉ slots := by
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    exact (show rowSource ∉ List.ofFn rowParentHeaders ++ rowScratch by decide) (base.injective eq ▸ hj)
  let seed : Stacks 8 prime := ⟨[],[],fun _ => [],fun i => S.R (base (rowParentHeaders i))⟩
  obtain ⟨z,R,m,exec,user,bill,loaded,other⟩ := copy seed v D (fun i => by simpa [D,off,seed] using words i)
    (fun i => (clean _ (mem i)).2) (clean _ tmp).2 (clean _ buf).2
  refine ⟨z,_,_,erase.seq exec,user.trans same,?_,fun i => ⟨(clean _ (mem i)).1,
    loaded i (fun h => False.elim (h i rfl))⟩,?_,by simp [D,payload],?_⟩
  · rw [← Nat.add_assoc n]
    exact paid.seq bill
  · intro j hj
    have empty := clean _ (List.mem_map_of_mem (f := base) (List.mem_append_right (List.ofFn rowParentHeaders) hj))
    refine ⟨empty.1,(other (base j) (fun i eq => ?_)).trans empty.2⟩
    have disjoint := (List.nodup_append.mp (show (List.ofFn rowParentHeaders ++ rowScratch).Nodup by decide)).2.2
    exact disjoint (rowParentHeaders i) (List.mem_ofFn.mpr ⟨i,rfl⟩) j hj (base.injective eq)
  · exact (other (base rowSource) (fun i eq => payload (eq ▸ mem i))).trans (by simp [D,payload])

/-- The parent state shared by consecutive scheduled MOVEs. -/
def RowMoveReady {T : ℕ} (base : Fin rowT ↪ Fin T) (p : CutoffNodeInput)
    (stock : ℕ) (S : Stacks T prime) : Prop :=
  MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
    rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) ∧
  cleanupWeight (S.L (base rowSource)) (S.R (base rowSource)) ≤ stock ∧
  ∀ j, j ∉ Set.range (rowSmall.trans base) → S.L j = [] ∧ S.R j = []

/-- Save the parent headers before running the charged split, framed child, and merge. -/
theorem scheduledRowMove {U P : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (i : Fin nodeChildren5.length)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    let regs := rowRegisters.trans base
    let fields := base ∘ rowDirectory
    let count := rowCounters.trans base
    let bank := rowSplit.trans base
    let payload := base rowSource
    let tmp := base rowTemp
    let buf := base rowBuffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ code : Pr P T Q prime U,
      ∀ (p c : CutoffNodeInput) (child : c.node = scheduledChild prime p.node i),
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks T prime),
      RecordPayload payload (fun _ => blank) 0 x S →
      let record := packedDescriptor c.node.width (CopyChildLayout.spectators c.node)
      let mass : volume prime record = p.cells := by
        rw [← scheduledChildVolume p i, ← child]
        simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
        ring
      c.root = p.root → c.cutoff = p.cutoff →
      ∀ stock, 1192*p.cells+4 ≤ stock → RowMoveReady base p stock S →
      ∀ price, MoveRowRun host entry base out c price →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+(prime+9)*(600*p.cells)+
          2000000000*p.cells+3*stock+
          1100*p.cells+4*T+2) ∧
        RecordPayload payload (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        RowMoveReady base p stock F := by
  intro regs fields count bank payload tmp buf r cut
  obtain ⟨save,snapshot⟩ := rowHeaderSnapshotCode host base ports baseOff
  obtain ⟨move,run⟩ := scheduledRowMoveFromArchive host base out apart ports baseOff outOff
    entry framed chain i capacity
  obtain ⟨reload,restore⟩ := rowReloadCode host base ports baseOff
  let work := (List.finRange T).filter (fun j => !((List.finRange 57).map (rowSmall.trans base)).contains j)
  have nd : work.Nodup := (List.nodup_finRange _).filter _
  have mem j : j ∈ work ↔ j ∉ Set.range (rowSmall.trans base) := by
    simp [work,Set.mem_range]
  have keep j : base (rowSmall j) ∉ work := fun h => (mem _).1 h ⟨j,rfl⟩
  refine ⟨((save.seq move).seq reload).seq (clearWorkTapes work),?_⟩
  intro p c child x u S data record mass root cutEq limit large ready price worker
  obtain ⟨ctrl,inputStock,workspace⟩ := ready
  have headerLeft := ctrl.left
  have scratch := ctrl.scratch
  have clock := ctrl.clock
  have radix := ctrl.radix
  have middle := ctrl.middle
  have inherited := ctrl.inherited
  have cutoff : S.R cut = binSyms c.root.width.size c.cutoff := by rw [root,cutEq]; exact ctrl.stop
  have bankBlank j : S.L (bank j) = [] ∧ S.R (bank j) = [] := by
    apply workspace
    rintro ⟨k,eq⟩
    have h := congrArg Fin.val (base.injective eq)
    change k.val = 57+j.val at h
    omega
  have left j := (bankBlank j).1
  have free j := (bankBlank j).2
  have vacant j (hj : j ∉ Set.range base) := workspace j (fun ⟨k,eq⟩ => hj ⟨rowSmall k,eq⟩)
  have ht := scratch rowTemp (by simp [rowScratch,parentMoveScratch])
  have hb := scratch rowBuffer (by simp [rowScratch,parentMoveScratch])
  obtain ⟨tl,tr⟩ := ht
  have br := hb.2
  have empty j := (scratch (rowCounters j) (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))).2
  have fresh (j : Fin 38) (hj : 3 ≤ j.val) : S.R (r j) = [] := by
    let k : Fin 35 := ⟨j.val-3,by omega⟩
    have eq : k.natAdd 3 = j := Fin.ext (by change 3+(j.val-3) = j.val; omega)
    apply (scratch _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k,congrArg _ eq⟩))).2
  have outside j : ports j ∉ Set.range base := by
    rintro ⟨k,eq⟩
    exact baseOff k ((mem_frameSlots ..).2 ⟨j,eq.symm⟩)
  obtain ⟨v,R,m,copy,user,copyCost,words,off⟩ := snapshot u S (fun j => (vacant _ (outside j)).2) tr br
  let D := {S with R := R}
  have same j : R (base j) = S.R (base j) := off _ (baseOff j)
  have input : RecordPayload payload (fun _ => blank) 0 x D := by
    simpa only [RecordPayload,D,payload,same] using data
  have runMove := run p c child x v D input left
  simp only [D,Function.Embedding.trans_apply,Function.comp_apply,same] at runMove
  obtain ⟨z,F,n,exec,zu,cost,result,size,kept⟩ := runMove free tl tr br empty clock radix middle
    fresh inherited cutoff (fun j hj away => ⟨(vacant j hj).1,(off j away).trans (vacant j hj).2⟩) price worker
  have bill := parentMoveHeaderBill p S r fields cut clock radix middle (root ▸ cutEq ▸ cutoff) inherited
  change 2*seedLoadBill (fun i => S.R (base (rowParentHeaders i)))+4*8+1 ≤ 600*p.cells at bill
  have archive := archivedHeaderFrameCost ports D S (base ∘ rowParentHeaders) p.cells
    (fun j => (vacant _ (outside j)).1) words bill
  have both : CleanupBound S F (m+n) (price+(prime+9)*(600*p.cells)+2000000000*p.cells+
      3*cleanupWeight (S.L payload) (S.R payload)) := by
    intro js nd
    have h := cost js nd
    have g := copyCost js nd
    change m + tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S + seedLoadBill (fun i => S.R (base (rowParentHeaders i))) at g
    change n + tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D + _ at h
    change _ + tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S + _
    change 4*_+1+(prime+8)*((frameSlots ports).map (fun j => (S.L j).length+(R j).length+2)).sum ≤ _ at archive
    rw [show prime+9 = (prime+8)+1 by omega,Nat.add_mul,Nat.one_mul]
    dsimp only [payload]
    omega
  obtain ⟨last,G,l,ret,sameUser,total,headers,cleanScratch,pl,pr⟩ := restore z F S _ _ both
    (fun j => (kept _ ((mem_frameSlots ..).2 ⟨j,rfl⟩)).2.trans (words j))
  obtain ⟨endState,endUser,erase⟩ := clearWorkTapes_exec host work nd last G
  let E := {G with L := fun j => if j ∈ work then [] else G.L j,
                   R := fun j => if j ∈ work then [] else G.R j}
  have clean j (h : j ∈ work) : E.L j = [] ∧ E.R j = [] := by simp [E,h]
  have paid := cleanupBound_clearBank work nd total (Nat.le_refl (tapeCharge cleanupWeight work G+1))
    (F := E) clean (fun j => by by_cases h : j ∈ work <;> simp [E,h])
  have blank j (hj : j ∈ work) : S.L j = [] ∧ S.R j = [] := by
    by_cases inside : j ∈ Set.range base
    · obtain ⟨k,rfl⟩ := inside
      induction k using Fin.addCases with
      | left k => exact False.elim (keep k hj)
      | right k => exact ⟨left k,free k⟩
    · exact vacant j inside
  have stock : tapeCharge cleanupWeight work S ≤ 4*T := by
    unfold tapeCharge
    rw [List.map_congr_left (g := fun _ => 4) (fun j h => by simp [cleanupWeight,(blank j h).1,(blank j h).2]),
      List.map_const',List.sum_replicate_nat]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 4 (show work.length ≤ T by simpa using nd.length_le_card)
  refine ⟨endState,E,_,((copy.seq exec).seq ret).seq erase,endUser.trans (sameUser.trans (zu.trans user)),?_,?_,?_⟩
  · intro js unique
    have reset := parentMoveResetBill p (embStk base S) ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
      rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer clock radix middle
      (root ▸ cutEq ▸ cutoff) inherited headerLeft scratch
    have reload : tapeCharge cleanupWeight (rowReloadSlots base) S + 600*p.cells ≤ 1100*p.cells := by
      simpa only [rowReloadSlots,tapeCharge,List.map_map,Function.comp_def,parentMoveReset,rowParentHeaders,rowScratch,embStk] using reset
    change cleanupWeight (S.L payload) (S.R payload) ≤ limit at inputStock
    apply (paid js unique).trans
    apply Nat.add_le_add_left
    omega
  · simpa only [E,RecordPayload,payload,rowSource,ite_eq_right (keep _),pl,pr] using result
  · refine ⟨ctrl.restore ?_,?_,fun j h => clean j ((mem j).2 h)⟩
    · intro j hj
      rcases List.mem_append.mp hj with head | scratchMem
      · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp head
        have safe : base (rowParentHeaders k) ∉ work := by fin_cases k <;> apply keep
        have h := headers k
        exact ⟨(if_neg safe).trans (h.1.trans (headerLeft k).symm),(if_neg safe).trans h.2⟩
      · have hj : j ∈ rowScratch := scratchMem
        have inside : ∀ j ∈ rowScratch, ∃ k, rowSmall k = j := by
          intro j hj
          have h : (rowScratch.all (fun i => decide (i.val < 57))) = true := by decide
          exact ⟨⟨j.val,of_decide_eq_true (List.all_eq_true.mp h _ hj)⟩,rfl⟩
        obtain ⟨k,rfl⟩ := inside j hj
        have h := cleanScratch _ hj
        have before := scratch _ hj
        exact ⟨(if_neg (keep k)).trans (h.1.trans before.1.symm),(if_neg (keep k)).trans (h.2.trans before.2.symm)⟩
    · change cleanupWeight (E.L payload) (E.R payload) ≤ limit
      simp only [E,payload,rowSource,ite_eq_right (keep _),pl,pr,cleanupWeight]
      dsimp only [payload,rowSource] at size
      omega

/-- Execution of a sequence of scheduled MOVEs in the recursive dispatcher's table. -/
def RowMoveSequence {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (entry : Pr P T Q prime U) (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T)
    (code : Fin nodeChildren5.length → Pr P T Q prime U) : Prop :=
  ∀ (p : CutoffNodeInput) {eligible} (steps : List (BandMoveAt p eligible))
    (price : Fin nodeChildren5.length → ℕ),
    (∀ op ∈ steps, MoveRowRun host entry base out op.child (price op.index)) →
    ∀ stock, 1192*p.cells+4 ≤ stock → ∀ x u S, RowMoveReady base p stock S →
    RecordPayload (base rowSource) (fun _ => blank) 0 x S →
    ∃ z G n, Exec host (steps.foldr (fun op tail => (code op.index).seq tail) (.act .done))
      (mk u S) n (mk z G) ∧ z.user = u.user ∧
      CleanupBound S G n ((steps.map (fun op => price op.index)).sum + steps.length*
        ((prime+9)*(600*p.cells)+2000000000*p.cells+3*stock+1100*p.cells+4*T+2)+1) ∧
      RecordPayload (base rowSource) (fun _ => blank) 0 (steps.foldl (fun y op => op.apply y) x) G ∧
      RowMoveReady base p stock G

private theorem scheduledRowMoves {U P : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    ∃ code, RowMoveSequence host entry base out code := by
  choose code run using fun i => scheduledRowMove host base out apart ports baseOff outOff entry framed chain i capacity
  refine ⟨code,?_⟩
  intro p eligible steps price
  induction steps with
  | nil =>
    intro _ stock _ x u S ready data
    refine ⟨u,S,1,Exec.act _ _,rfl,?_,data,ready⟩
    intro js _
    simp [Nat.add_comm]
  | cons op steps ih =>
    intro calls stock large x u S ready data
    obtain ⟨v,F,n,exec,user,bill,result,next⟩ := run op.index p op.child op.node x u S data
      op.root op.cutoff stock large ready (price op.index) (calls op List.mem_cons_self)
    obtain ⟨z,G,m,tail,same,cost,output,finalState⟩ := ih
      (fun child h => calls child (List.mem_cons_of_mem _ h)) stock large (op.apply x) v F next
      (op.castOutput x _ _ result)
    refine ⟨z,G,_,exec.seq tail,same.trans user,?_,output,finalState⟩
    intro js nd
    apply ((bill.seq cost) js nd).trans
    apply Nat.add_le_add_left
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul steps.length]
    omega

/-- The parent directory price agrees with the child price in the width induction. -/
theorem scheduledChildCallOfSmaller {p : CutoffNodeInput} {blocks : ℕ} {D R : ℝ}
    {run : CutoffNodeInput → ℕ → Prop} (pos : p.root.Positive)
    (rows : 142080^(p.depth+1) ∣ p.root.rows) (label : p.root.beforeH = blocks*prime^(64*p.root.width))
    (smaller : ∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → run c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node))
    (i : Fin nodeChildren5.length) : ScheduledChildCall run D R p i := by
  intro c node root depth path cutoff active
  have shrink : c.node.width < p.node.width := by
    rw [node]
    change nodeChildren5[i.val]*(p.node.width/64) < p.node.width
    rw [p.width,Nat.mul_div_cancel_left _ (by decide)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (nodeChildren5_le _) (by decide)) (by omega)
  have child := smaller c shrink (root ▸ pos) (by simpa only [root,depth] using rows) (root ▸ label) active
  simpa only [cutoff,depth,path,List.length_append,List.length_singleton,node] using child

/-- Pack the selected coordinate interval around the native recursive child on record
tape 24, for either a COPY or a MOVE occurrence. -/
theorem scheduledRowIntervalPayload {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (index : Fin nodeChildren5.length)
    (lo hi axes : ℕ) (positive : 0 < axes) (ordered : lo ≤ hi) (fits : hi ≤ axes)
    (rank : nodeChildren5[index.val] = hi-lo) (width : CutoffNodeInput → ℕ)
    (nonempty : ∀ p, 0 < width p) (volume_eq : ∀ p, (prime^(p.w+1))^(axes+axes)*width p = p.cells) :
    let N := rowSwapBlock.tapes+35
    ∃ (worker : Pr P T Q prime U) (code : Pr P (N+T) Q prime U) (setup swaps rate : ℕ),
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
    ∃ op : BandMoveAt p (fun _ => True), op.index = index ∧
      PackedIntervalRun host worker (base rowSource) code setup swaps rate lo hi axes (width p)
        ordered fits p op ∧
      (∀ {S F : Stacks T prime}, (∀ k, k ≠ base rowSource → S.L k = F.L k ∧ S.R k = F.R k) →
        available S → available F) ∧
      ∀ x u S, RecordPayload (base rowSource) (fun _ => blank) 0 x S → available S →
      ∃ z F n, Exec host worker (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L (base rowSource)) (S.R (base rowSource))) ∧
        RecordPayload (base rowSource) (fun _ => blank) 0 (op.apply x) F ∧ available F := by
  intro N
  obtain ⟨worker,run⟩ := scheduledRowMove host base out apart ports baseOff outOff entry framed chain index capacity
  obtain ⟨code,setup,swaps,rate,compile⟩ := intervalPayloadBank host worker (base rowSource) swapRoom lo hi axes
    positive ordered fits
  refine ⟨worker,code,setup,swaps,rate,?_⟩
  intro p blocks pos rows label wide D R smaller available price
  let W := width p
  let lane := phaseIntervalChild lo hi (p.w+1) W axes
  obtain ⟨op,atIndex⟩ := BandMoveAt.atIndex (eligible := fun _ => True) p blocks pos rows label index
    (wideChildActive p index wide) trivial
  have laneWidth : op.record.width = lane.width := by
    change op.child.node.width = (hi-lo)*(p.w+1)
    rw [op.node,atIndex]
    change nodeChildren5[index.val]*(p.node.width/64) = _
    rw [rank,p.width,Nat.mul_div_cancel_left _ (by decide)]
  have transfer {S F : Stacks T prime} (same : ∀ j, j ≠ base rowSource → S.L j = F.L j ∧ S.R j = F.R j)
      (h : available S) : available F := by
    refine ⟨h.1.restore ?_,?_⟩
    · intro j hj
      have miss : j ≠ rowSource := fun eq =>
        (show rowSource ∉ List.ofFn rowParentHeaders ++ rowScratch by decide) (eq ▸ hj)
      have preserved := same _ (base.injective.ne miss)
      exact ⟨preserved.1.symm,preserved.2.symm⟩
    · intro j off
      have preserved := same j (fun eq => off ⟨56,eq.symm⟩)
      exact ⟨preserved.1.symm.trans (h.2 j off).1,preserved.2.symm.trans (h.2 j off).2⟩
  refine ⟨op,atIndex,compile p op W (nonempty p) (volume_eq p) laneWidth,fun same h => transfer same h,?_⟩
  intro x u S data ok
  have node : op.child.node = scheduledChild prime p.node index := atIndex ▸ op.node
  have call := scheduledChildCallOfSmaller pos rows label smaller index op.child node op.root op.depth
    (atIndex ▸ op.path) op.cutoff op.active
  let stock := cleanupWeight (S.L (base rowSource)) (S.R (base rowSource))
  obtain ⟨z,F,n,exec,user,bill,result,ctrl,_,free⟩ := run p op.child node x u S data op.root op.cutoff
    (1192*p.cells+4+stock) (by omega) ⟨ok.1,by dsimp [stock]; omega,ok.2⟩ _ call
  refine ⟨z,F,n,exec,user,?_,op.castOutput x _ _ result,ctrl,free⟩
  intro js nd
  apply (bill js nd).trans
  apply Nat.add_le_add_left
  dsimp only [price,stock]
  omega

theorem scheduledRowBasisPayload {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (stage : Fin 9) (phase : StageRun)
    (j : CopyIndex ⊕ MoveIndex) :
    let spec := basisOccurrence j
    let index := spec.child stage phase
    let N := rowSwapBlock.tapes+35
    ∃ (worker : Pr P T Q prime U) (code : Pr P (N+T) Q prime U) (setup swaps rate : ℕ),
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
    ∃ op : BandMoveAt p (fun _ => True), op.index = index ∧
      PackedIntervalRun host worker (base rowSource) code setup swaps rate spec.lo spec.hi 8 p.stageWidth
        spec.ordered spec.fits p op ∧
      (∀ {S F : Stacks T prime}, (∀ k, k ≠ base rowSource → S.L k = F.L k ∧ S.R k = F.R k) →
        available S → available F) ∧
      ∀ x u S, RecordPayload (base rowSource) (fun _ => blank) 0 x S → available S →
      ∃ z F n, Exec host worker (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L (base rowSource)) (S.R (base rowSource))) ∧
        RecordPayload (base rowSource) (fun _ => blank) 0 (op.apply x) F ∧ available F := by
  intro spec index N
  exact scheduledRowIntervalPayload host base out apart ports baseOff outOff entry framed chain capacity
    swapRoom index spec.lo spec.hi 8 (by decide) spec.ordered spec.fits (spec.rank stage phase)
    CutoffNodeInput.stageWidth (fun p => Nat.pos_of_mul_pos_left (show 0 < (prime^(p.w+1))^16*p.stageWidth by
      rw [p.stageCells]
      exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))))
    (fun p => p.stageCells)

def BasisPayloadEffect {P U : Type} {T L Q : ℕ}
    (table : P → Pr P (((rowSwapBlock.tapes+35)+T)) Q prime U) (code : Pr P L Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin (((rowSwapBlock.tapes+35)+T))) (src : Fin (((rowSwapBlock.tapes+35)+T))) (share : Fin T ↪ Fin (((rowSwapBlock.tapes+35)+T)))
    (embed : Fin (((rowSwapBlock.tapes+35)+T)) ↪ Fin L) (fan : Fin (142081+2) ↪ Fin L)
    (A B' : List (FlatCoordinateSchedule.Op 16)) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L)
    (helper : Fin 142081) (spec : BasisOccurrence) (available : Stacks T prime → Prop)
    (p : CutoffNodeInput) (price setup swaps rate basisRate : ℕ) : Prop :=
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let ready := fun (record : List (Fin (prime+4))) (dest : ℤ → Fin 4) (q : ℤ) => RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks (((rowSwapBlock.tapes+35)+T)) prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
    let V := M^16*W
    let work := fun (stages : List (FlatCoordinateSchedule.Op 16)) (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin L)
      (S : Stacks L prime) => ∀ i, i ≠ segmentSource stages → ∀ h,
        (phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).tape i h =
          readAt blank (S.L (ports i)) (S.R (ports i))
            (h-(phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).head i)
    ∀ record dest q (initial : Fin V → ZMod 2) (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks L prime) (seed : Stacks (((rowSwapBlock.tapes+35)+T)) prime),
      (∀ k, k ≠ src → S.L (embed k) = seed.L k ∧ S.R (embed k) = seed.R k) →
      ready record dest q initial seed → clean seed → available (embStk share seed) →
      HelperFan fan x S → work A a S → work B' b S →
      ∃ z F n, ∃ y : Fin V → ZMod 2, Exec (fun j => embProg embed id (table j)) code (mk u S) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound S F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
          3*cleanupWeight (S.L (embed src)) (S.R (embed src))+basisRate*V+390) ∧
        HelperFan fan (Function.update x helper y) F ∧
        ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord (p.w+1) spec.edge) s,h)) =
          x helper (copyAddress.symm (s,h))

/-- Apply the selected basis changes around the framed interval worker. -/
theorem scheduledRowBasisConversion (j : CopyIndex ⊕ MoveIndex) :
    ∃ A B' : List (FlatCoordinateSchedule.Op 16), ∀ {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (stage : Fin 9) (phase : StageRun),
    let spec := basisOccurrence j
    let index := spec.child stage phase
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := N)
    let src := (scheduledRecordPorts ports) 24
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
    let table := fun l => embProg share id (host l)
    ∃ (L : ℕ) (embed : Fin (N+T) ↪ Fin L)
      (fan : Fin (142081+2) ↪ Fin L) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L),
    let helper := spec.owner stage phase
    embed src = fan (helper.castAdd 2) ∧
    (∀ k, k ≠ src → ∀ i, fan i ≠ embed k) ∧
    (∀ k, k ≠ segmentSource A → ∀ i, fan i ≠ a k) ∧
    (∀ k, k ≠ segmentSource B' → ∀ i, fan i ≠ b k) ∧ CopyBasisSeedLayout embed fan A B' a b ∧
    (stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
     stateCount (FlatCoordinateCleanSchedule.program B') ≤ Q →
    ∃ (code : Pr P L Q prime U) (setup swaps rate basisRate : ℕ),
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
    BasisPayloadEffect table code ports src share embed fan A B' a b helper spec available p price setup swaps rate basisRate ) := by
  obtain ⟨A,B',basis⟩ := placedBasisInterval _ _ _ (basisOccurrence j).ordered (basisOccurrence j).fits (basisOccurrence j).profile
  refine ⟨A,B',?_⟩
  intro P U T Q host base out apart archive baseOff outOff entry framed chain capacity swapRoom stage phase
  intro spec index N ports src share table
  obtain ⟨worker,program,setup,swaps,rate,run⟩ := scheduledRowBasisPayload host base out apart _ baseOff outOff entry framed chain capacity swapRoom stage phase j
  obtain ⟨L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,wrap⟩ := basis src (spec.owner stage phase)
  refine ⟨L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,?_⟩
  intro qa qb
  obtain ⟨code,basisRate,convert⟩ := wrap table program qa qb
  refine ⟨code,setup,swaps,rate,basisRate,?_⟩
  intro p blocks pos rows label wide D R smaller available price
  unfold BasisPayloadEffect
  intro W M inst ready clean V work record dest q initial x u S seed seedFrame stored free privateReady live pre post
  obtain ⟨op,_,pack,transfer,childRun⟩ := run p blocks pos rows label wide D R smaller
  let lane := phaseIntervalChild spec.lo spec.hi (p.w+1) W
  let size := phaseIntervalChild_volume spec.ordered spec.fits (p.w+1) W
  have stagePositive : 0 < W := Nat.pos_of_mul_pos_left (show 0 < V by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide)))
  have runInterval := pack record dest q price available
    (fun same => transfer (fun k h => ⟨(same k h).1.symm,(same k h).2.symm⟩)) childRun
  apply convert (p.w+1) W stagePositive x u S (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) live pre post
  intro loaded v D' word basisFrame
  have frame k (ne : k ≠ src) := And.intro ((basisFrame k ne).1.trans (seedFrame k ne).1) ((basisFrame k ne).2.trans (seedFrame k ne).2)
  suffices result : ∃ z F n, Exec table program (mk v D') n (mk z F) ∧ z.user = v.user ∧
      CleanupBound D' F n (price+3*cleanupWeight (D'.L src) (D'.R src)+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
      ready record dest q (fun k => Shared50RecursiveNodeRows.transpose (one_dvd lane.rows)
        (fun k => loaded (k.cast size)) (k.cast size.symm)) F ∧ clean F ∧ available (embStk share F) by
    obtain ⟨z,F,n,run,user,bill,out,_⟩ := result
    refine ⟨z,F,n,run,user,?_,fun h => ?_⟩
    · rw [Nat.add_right_comm price] at bill
      exact bill
    · simpa only [List.map_ofFn] using out.src h
  apply runInterval (fun k => loaded (k.cast size)) v D'
  · apply stored.returnPayload (outBank := scheduledRecordPorts ports)
      (fun k ne => frame _ ((scheduledRecordPorts ports).injective.ne ne))
    intro h
    simpa only [List.map_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq] using (word h).symm
  · intro k hk
    have ne : ports k ≠ (scheduledRecordPorts ports) 24 := by
      intro eq
      have e := congrArg Fin.val eq
      change k.val = 24 at e
      omega
    exact ⟨(frame _ ne).1.trans (free k hk).1,(frame _ ne).2.trans (free k hk).2⟩
  · apply transfer _ privateReady
    intro k ne
    have off : share k ≠ (scheduledRecordPorts ports) 24 := by
      rw [← show share (base rowSource) = (scheduledRecordPorts ports) 24 from Record.payloadBank_shared ..]
      exact share.injective.ne ne
    exact ⟨(frame _ off).1.symm,(frame _ off).2.symm⟩

/-- Route the enabled MOVE interval on either side of COPY to its literal owner
tapes. Only the child positions of the selected edges enter the price. -/
theorem scheduledRowOwnerInterval {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    ∃ code : Fin nodeChildren5.length → Pr P T Q prime U, ∀ (p : CutoffNodeInput) (blocks : ℕ),
    p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) →
    ∀ (stage : Fin 9) (phase : StageRun) (afterCopy : Bool),
    let index := fun e => phaseChildPositions.choose (stage,phase,e)
    let edges := List.ofFn (selectedPhaseIndex afterCopy)
    64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    ∀ stock, 1192*p.cells+4 ≤ stock →
    let ready := fun S : Stacks T prime =>
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) ∧
      ∀ j, j ∉ Set.range (rowSmall.trans base) → S.L j = [] ∧ S.R j = []
    let bank := fun j : Fin 142081 => Record.payloadBank j (base rowSource)
    let table := fun l : Fin 142081 × P => embProg (bank l.1) (Prod.mk l.1) (host l.2)
    let target := fun e : MoveIndex => ownerTape stage phase.1 phase.2 (paidRegister e.val)
    let program := fun e => embProg (bank (target e)) (Prod.mk (target e)) (code (index e))
    let price := fun e => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
      (scheduledChild prime p.node (index e))+(prime+9)*(600*p.cells)+2000000000*p.cells+3*stock+1100*p.cells+4*T+2
    ∃ steps : List (PhaseBandMove p stage phase (fun _ => True)),
      steps.map PhaseBandMove.edge = edges ∧ (steps.map (fun op => op.move.index)).Nodup ∧
      ∀ (data : Fin 142081 → Fin p.cells → ZMod 2) u S,
      (∀ j, RecordPayload (j.castAdd T) (fun _ => blank) 0 (data j) S) →
      (∀ j : Fin 142081, cleanupWeight (S.L (j.castAdd T)) (S.R (j.castAdd T)) ≤ stock) →
      ready (embStk (Fin.natAddEmb 142081) S) →
      let result := steps.foldl (fun x op => Function.update x (target op.edge) (op.move.apply (x (target op.edge)))) data
      ∃ z F n, Exec table (edges.foldr (fun e tail => (program e).seq tail) (.act .done)) (mk u S) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound S F n ((edges.map price).sum+1) ∧
        (∀ j, RecordPayload (j.castAdd T) (fun _ => blank) 0 (result j) F) ∧
        (∀ j : Fin 142081, cleanupWeight (F.L (j.castAdd T)) (F.R (j.castAdd T)) ≤ stock) ∧
        ready (embStk (Fin.natAddEmb 142081) F) := by
  choose code run using fun i => scheduledRowMove host base out apart ports baseOff outOff entry framed chain i capacity
  refine ⟨code,?_⟩
  intro p blocks pos rows label stage phase afterCopy index edges wide D R smaller stock fits ready bank table target program price
  obtain ⟨steps,order,nd⟩ := selectedPhaseMoves p blocks pos rows label stage phase afterCopy (fun _ => True) (fun _ => wideChildActive p _ wide) (fun _ => trivial)
  refine ⟨steps,order,nd,?_⟩
  have transfer {S F : Stacks T prime} (same : ∀ j, j ≠ base rowSource → S.L j = F.L j ∧ S.R j = F.R j)
      (h : ready S) : ready F := by
    refine ⟨h.1.restore ?_,?_⟩
    · intro j hj
      have miss : j ≠ rowSource := fun eq =>
        (show rowSource ∉ List.ofFn rowParentHeaders ++ rowScratch by decide) (eq ▸ hj)
      have preserved := same _ (base.injective.ne miss)
      exact ⟨preserved.1.symm,preserved.2.symm⟩
    · intro j off
      have preserved := same j (fun eq => off ⟨56,eq.symm⟩)
      exact ⟨preserved.1.symm.trans (h.2 j off).1,preserved.2.symm.trans (h.2 j off).2⟩
  change steps.map PhaseBandMove.edge = edges at order
  rw [← order]
  have charge (ls : List (PhaseBandMove p stage phase (fun _ => True))) :
      (ls.map PhaseBandMove.edge).map price = ls.map (price ∘ PhaseBandMove.edge) := by
    induction ls with
    | nil => rfl
    | cons op tail ih => exact congrArg (List.cons (price op.edge)) ih
  simp only [List.foldr_map,charge]
  apply moveOwnerSequence host (base rowSource) code stage phase PhaseBandMove.edge steps
    (fun op => op.move.apply) (price ∘ PhaseBandMove.edge) stock ready transfer
  intro op mem x u S data weight h
  have atEdge : op.move.index = index op.edge := op.position
  have call := scheduledChildCallOfSmaller pos rows label smaller op.move.index op.move.child
    op.move.node op.move.root op.move.depth op.move.path op.move.cutoff op.move.active
  rw [← op.position]
  obtain ⟨z,F,n,exec,user,cost,result,ctrl,stockBound,clean⟩ := run op.move.index p op.move.child op.move.node
    x u S data op.move.root op.move.cutoff stock fits ⟨h.1,weight,h.2⟩ _ call
  have priced : CleanupBound S F n (price op.edge) := by
    dsimp only [price]
    rw [← atEdge]
    exact cost
  exact ⟨z,F,n,exec,user,priced,op.move.castOutput x _ _ result,stockBound,ctrl,clean⟩

/-- Install the row dispatcher with disjoint concrete MOVE registers and split tapes. -/
theorem concreteRecursiveRows {U K : Type} (blocks : ℕ) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type),
    let caller := Fin.castAddEmb N (n := rowT)
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (rowT+N) Q prime U
    ∃ (dst : Fin (142081+2) ↪ Fin (rowT+N)) (stopCode : Prog) (stopProcedures : P → Prog),
    ∀ (host : Label → Prog) (wide : Prog),
    host none = recursiveBandDispatch (rowCompare.trans caller) wide stopCode →
    (∀ f, host (some (.inl f)) = stopProcedures f) →
    ∃ (Z : ℕ) (base : Fin rowT ↪ Fin Z) (out : Fin (142081+2) ↪ Fin Z) (D R : ℝ),
    ∃ ports : Fin 8 ↪ Fin Z, ∃ apart : ∀ i j, base i ≠ out j,
    (∀ i, rowMergeBank base out apart i ∉ frameSlots ports) ∧ (∀ i, base i ∉ frameSlots ports) ∧
    (∀ i, out i ∉ frameSlots ports) ∧
    ∃ (A : Type) (outer : A → Pr A Z Q prime U) (entry : A) (branch snapshot framed : Pr A Z Q prime U),
      (∃ code, RowMoveSequence outer (.call entry) base out code) ∧
      RowHeaderSnapshot outer snapshot base ports ∧
      SuspendedBank outer (((.call entry) : Pr A Z Q prime U).seq (clearWorkTapes (frameSlots ports)))
        (frameSlots ports) framed ∧
      let valid := fun p : CutoffNodeInput => p.root.Positive ∧ 142080^(p.depth+1) ∣ p.root.rows ∧
        p.root.beforeH = blocks*prime^(64*p.root.width) ∧ p.cutoff < p.node.width
      let rows := fun code => MoveRowRun outer code base out
      let actual := rows (.call entry)
      let inner := fun code => ScheduledMoveRun host code rowSplit caller dst (caller ∘ rowHeaders) (rowCompare.trans caller)
      let price := fun p : CutoffNodeInput => cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node
      (∀ p price, actual p price → FramedMoveRowRun outer framed base out ports p price) ∧
      (∀ p, valid p → ∀ lam : ℝ, M8.Machine.BudgetBound.tau ≤ lam → 1-Layer.SelectedMoments.bitSaving < lam →
        (price p : ℝ) ≤
          (2*D/(1-((42 : ℝ)/64)^(lam-(1-Layer.SelectedMoments.bitSaving)))*(p.node.width : ℝ)^lam+
            R*(p.node.width : ℝ)^(1-Layer.SelectedMoments.bitSaving)*
              (p.cutoff : ℝ)^(1-(1-Layer.SelectedMoments.bitSaving)))*volume prime p.node) ∧
      (∀ p, valid p → 49*(42*(p.w+1)) ≤ 4096*p.cutoff → actual p (price p)) ∧
      ((∀ p, valid p → 64*p.cutoff < 49*(p.w+1) →
        rows branch p (wideRowBudget D R p) → inner wide p (wideRowBudget D R p)) →
        ∀ p, valid p → actual p (price p) ∧ inner (.call none) p (price p)) := by
  let r₀ := Fin.castLEEmb (by decide : 38 ≤ 57)
  let f₀ := (Fin.natAddEmb 39 (m := 6)).trans (Fin.castLEEmb (by decide : 45 ≤ 57))
  let c₀ := (Fin.natAddEmb 45 (m := 9)).trans (Fin.castLEEmb (by decide : 54 ≤ 57))
  let reset := parentMoveReset r₀ f₀ 38 c₀ 54 55
  have mapped : reset.map rowSmall = parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
      rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have disjoint (i j) : rowSplit i ≠ rowSmall j := by
    intro eq
    have h := congrArg Fin.val eq
    change 57+i.val = j.val at h
    omega
  obtain ⟨states,build⟩ := installedRecursiveRows (U := U) (K := K) blocks rowFan rowHeaders rowCompare
    rowRegisters rowDirectory rowCounters rowSplit rowSource rowTemp rowBuffer (mapped ▸ (show reset.Nodup by decide).map rowSmall.injective)
    (by rw [← mapped]; simpa [rowSource] using (show (56 : Fin 57) ∉ reset by decide))
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  refine ⟨max states (q+q),?_⟩
  intro Q capacity
  obtain ⟨N,P,build⟩ := build ((le_max_left ..).trans capacity)
  refine ⟨N,P,?_⟩
  intro caller Label Prog
  let regs := rowRegisters.trans caller
  let fields := caller ∘ rowDirectory
  let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
  let cut := regs 38
  let bank := rowSplit.trans caller
  let embed := rowSmall.trans caller
  have away i j : bank i ≠ embed j := caller.injective.ne (disjoint i j)
  obtain ⟨dst,stopCode,stopProcedures,table⟩ := build
    (fun j k => embed.injective.ne ((show ∀ j k, f₀ j ≠ r₀ k by decide) j k))
    (fun k => embed.injective.ne ((show ∀ k : Fin 39, c₀ 2 ≠ k.castLE (by decide : 39 ≤ 57) by decide) k))
    (fun j => embed.injective.ne ((show ∀ j, f₀ j ≠ c₀ 2 by decide) j))
    (fun j k => away j _) (fun j => away j _) (fun j => away j _) (fun j => away j _)
    (embed.injective.ne (by decide : (54 : Fin 57) ≠ 55))
    (fun k => ⟨embed.injective.ne ((show ∀ k : Fin 39, (54 : Fin 57) ≠ k.castLE (by decide) by decide) k),
      embed.injective.ne ((show ∀ k : Fin 39, (55 : Fin 57) ≠ k.castLE (by decide) by decide) k)⟩)
    (embed.injective.ne (by decide : (54 : Fin 57) ≠ c₀ 2)) (embed.injective.ne (by decide : (55 : Fin 57) ≠ c₀ 2))
    (fun j => (away j _).symm) (embed.injective.ne (by decide : (56 : Fin 57) ≠ c₀ 2))
    (fun k => embed.injective.ne ((show ∀ k : Fin 39, (56 : Fin 57) ≠ k.castLE (by decide) by decide) k))
    ((show ([56,54,c₀ 0] : List (Fin 57)).Nodup by decide).map embed.injective)
    ((show ([rowSource,rowTemp,rowSplit (Fin.succ 0)] : List (Fin rowT)).Nodup by decide).map caller.injective)
  refine ⟨dst,stopCode,stopProcedures,?_⟩
  intro host wide entryInstalled stopsInstalled
  obtain ⟨Z,W,J,base,out,D,R,ports,apartBanks,baseOff,outOff,link⟩ := table host wide entryInstalled stopsInstalled
  refine ⟨Z,base,out,D,R,ports,apartBanks,rowMergeBank_off_archive base out apartBanks ports baseOff outOff,baseOff,outOff,?_⟩
  let A := Option (W ⊕ J) ⊕ (Fin 8 × Bool)
  let label (f : W) : A := .inl (some (.inl f))
  let bandLabel (j : J) : A := .inl (some (.inr j))
  obtain ⟨branch,stop,wideBody,bandBody,linked⟩ := link label bandLabel
  let entry : A := .inl none
  let cleared : Pr A Z Q prime U := ((.call entry) : Pr A Z Q prime U).seq (clearWorkTapes (frameSlots ports))
  let outer : A → Pr A Z Q prime U
    | .inl none => recursiveBandDispatch (rowCompare.trans base) branch stop
    | .inl (some (.inl f)) => wideBody f
    | .inl (some (.inr j)) => bandBody j
    | .inr f => frameProcedure ports Sum.inr cleared f
  have chain : SuspendedBank outer cleared (frameSlots ports) (frameEntry Sum.inr cleared 8 le_rfl) := by
    simpa only [frameSlots,List.map_reverse,List.map_map,Function.comp_def] using
      frameProcedure_installed ports Sum.inr cleared outer (fun _ => rfl) 8 le_rfl
  have run := linked outer entry rfl (fun _ => rfl) (fun _ => rfl)
  have headers : moveSeedHeaders r fields cut = caller ∘ rowHeaders := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨snapshot,save⟩ := rowHeaderSnapshotCode outer base ports baseOff
  have sequence := scheduledRowMoves outer base out apartBanks ports baseOff outOff (.call entry) _ chain
    ((le_max_right ..).trans capacity)
  refine ⟨A,outer,entry,branch,snapshot,_,sequence,save,chain,?_⟩
  constructor
  · intro p price actual
    unfold FramedMoveRowRun
    intro slots x u S vacant rows words clock cut clear
    have distinct : slots.Nodup := frameSlots_nodup ports
    apply HeaderRowRunFrom.suspend distinct chain actual (fun i => baseOff _) outOff
      (fun j => baseOff _) (fun j => baseOff _) x u S _ rows words clock cut clear
    intro j privateTape
    by_cases mem : j ∈ slots
    · simp [clearSlots,replaceBank,mem]
    · simpa [clearSlots,replaceBank,mem] using vacant j privateTape mem
  dsimp only [MoveRowRun]
  rw [← headers]
  apply run
  intro k j
  have mappedHeader : moveSeedHeaders r fields cut j = embed (moveSeedHeaders r₀ f₀ 38 j) := by
    fin_cases j <;> rfl
  exact mappedHeader ▸ away k _

end IntegerMultBounds.MathlibTM2.M6.BitNode
