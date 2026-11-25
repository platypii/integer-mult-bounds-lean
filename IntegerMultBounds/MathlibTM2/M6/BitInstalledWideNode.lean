module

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
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
      ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) →
        (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) → 64*p.cutoff < 49*(p.w+1) →
        (∀ i : Fin nodeChildren5.length, 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) → ScheduledChildCall (HeaderRowRun host (.call none)
          (((withHelperPort (intervalOwners 142080)).trans split).trans caller) dst
          (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) D R p i) →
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

/-- Both branches of this dispatcher return the same packed rows at one tree rate.
The remaining transport obligation concerns only scheduled recursive calls. -/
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
    ∃ (Z : ℕ) (W J : Type) (base : Fin B ↪ Fin Z) (out : Fin (142081+2) ↪ Fin Z) (D R : ℝ),
      ∀ {A : Type} (wideLabel : W → A) (bandLabel : J → A),
      let Proc := Pr A Z Q prime U
      ∃ (dispatch : Proc) (wideBody : W → Proc) (bandBody : J → Proc),
      ∀ (outer : A → Proc) (entry : A), outer entry = dispatch →
      (∀ f, outer (wideLabel f) = wideBody f) → (∀ j, outer (bandLabel j) = bandBody j) →
      let valid := fun p : CutoffNodeInput => p.root.Positive ∧ 142080^(p.depth+1) ∣ p.root.rows ∧
        p.root.beforeH = blocks*prime^(64*p.root.width) ∧ p.cutoff < p.node.width
      let actual := HeaderRowRun outer (.call entry) (inputFan.trans base) out (base ∘ inputFields)
        (compare.trans base) (fun j => j ∉ Set.range base)
      let child := HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
        dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let price := fun p : CutoffNodeInput => cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node
      (∀ p, valid p → ∀ lam : ℝ, M8.Machine.BudgetBound.tau ≤ lam → 1-Layer.SelectedMoments.bitSaving < lam →
        (price p : ℝ) ≤
          (2*D/(1-((42 : ℝ)/64)^(lam-(1-Layer.SelectedMoments.bitSaving)))*(p.node.width : ℝ)^lam+
            R*(p.node.width : ℝ)^(1-Layer.SelectedMoments.bitSaving)*
              (p.cutoff : ℝ)^(1-(1-Layer.SelectedMoments.bitSaving)))*volume prime p.node) ∧
      (∀ p, valid p → 49*(42*(p.w+1)) ≤ 4096*p.cutoff → actual p (price p)) ∧
      ((∀ p, valid p → 64*p.cutoff < 49*(p.w+1) → ∀ i : Fin nodeChildren5.length, 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) →
        ScheduledChildCall actual D R p i → ScheduledChildCall child D R p i) →
        ∀ p, valid p → actual p (price p)) := by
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
  refine ⟨_,Option F,J,base,out,D,R,?_⟩
  intro A wideLabel bandLabel Proc
  obtain ⟨stop,stopping⟩ := compile bandLabel
  obtain ⟨branch,procedures,run⟩ := make wideLabel ((compare.trans front).trans work)
  refine ⟨recursiveBandDispatch (compare.trans base) branch stop,procedures,
    fun f => embProg ext bandLabel (body f),?_⟩
  intro outer entry dispatch wideInstalled bandInstalled
  obtain ⟨_,step⟩ := run outer wideInstalled D R (le_max_left ..) ((le_max_left ..).trans (le_max_left ..))
  intro valid actual child off price
  dsimp only [actual]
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
      (children : ∀ i : Fin nodeChildren5.length, 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) → ScheduledChildCall child D R p i) :
      runs branch p (⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊+
        ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)) := by
    intro x u S empty rows words clock cutoff clear
    apply step p ok.1 ok.2.1 ok.2.2.1 off large children x u S
      (fun j hj => empty j (by change B+M ≤ j.val at hj; omega)) rows words clock cutoff clear
  have roomD : 1 ≤ D := (le_max_left ..).trans (le_max_right ..)
  refine ⟨fun p ok lam exponent gap => cutoffNodeBudget_closed p ok.2.2.2 ok.2.1 D R lam
    (zero_le_one.trans roomD) (le_max_right ..) exponent gap,?_⟩
  constructor
  · intro p ok fits
    apply headerRowDispatchAt outer entry _ _ _ _ _ branch stop dispatch D R roomD p ok.2.2.2 (baseRun p ok)
    intro large
    apply wideRun p ok large
    intro i above
    have limit := Nat.mul_le_mul_right (p.w+1) (nodeChildren5_le i)
    omega
  · intro transport
    apply headerRowDispatch outer entry _ _ _ _ _ branch stop dispatch D R roomD blocks baseRun
    intro p ok large children
    exact wideRun p ok large (fun i above => transport p ok large i above (children i))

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

/-- The same caller-visible tapes and blank workspace at each recursive entry. -/
abbrev MoveRowCall {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (entry : P)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) :=
  HeaderRowRun host (.call entry) (rowFan.trans base) out (base ∘ rowHeaders)
    (rowCompare.trans base) (fun j => j ∉ Set.range base)

private theorem suffixRange (b n : ℕ) :
    (fun j => j ∉ Set.range (Fin.castAddEmb n (n := b))) = Set.range (Fin.natAddEmb b (m := n)) := by
  rw [outsidePrefix _ (fun _ => rfl)]
  funext j
  apply propext
  constructor
  · intro ge
    refine ⟨⟨j.val-b,by omega⟩,Fin.ext ?_⟩
    change b+(j.val-b) = j.val
    omega
  · rintro ⟨i,rfl⟩
    exact Nat.le_add_right _ _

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
    ∃ (Z : ℕ) (A : Type) (outer : A → Pr A Z Q prime U) (entry : A)
      (base : Fin rowT ↪ Fin Z) (out : Fin (142081+2) ↪ Fin Z) (D R : ℝ),
      let valid := fun p : CutoffNodeInput => p.root.Positive ∧ 142080^(p.depth+1) ∣ p.root.rows ∧
        p.root.beforeH = blocks*prime^(64*p.root.width) ∧ p.cutoff < p.node.width
      let actual := MoveRowCall outer entry base out
      let child := MoveRowCall host none caller dst
      let price := fun p : CutoffNodeInput => cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node
      (∀ p, valid p → ∀ lam : ℝ, M8.Machine.BudgetBound.tau ≤ lam → 1-Layer.SelectedMoments.bitSaving < lam →
        (price p : ℝ) ≤
          (2*D/(1-((42 : ℝ)/64)^(lam-(1-Layer.SelectedMoments.bitSaving)))*(p.node.width : ℝ)^lam+
            R*(p.node.width : ℝ)^(1-Layer.SelectedMoments.bitSaving)*
              (p.cutoff : ℝ)^(1-(1-Layer.SelectedMoments.bitSaving)))*volume prime p.node) ∧
      (∀ p, valid p → 49*(42*(p.w+1)) ≤ 4096*p.cutoff → actual p (price p)) ∧
      ((∀ p, valid p → 64*p.cutoff < 49*(p.w+1) → ∀ i : Fin nodeChildren5.length, 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) →
        ScheduledChildCall actual D R p i → ScheduledChildCall child D R p i) →
        ∀ p, valid p → actual p (price p)) := by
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
  refine ⟨states,?_⟩
  intro Q capacity
  obtain ⟨N,P,build⟩ := build capacity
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
  obtain ⟨Z,W,J,base,out,D,R,link⟩ := table host wide entryInstalled stopsInstalled
  let A := Option (W ⊕ J)
  let label (f : W) : A := some (.inl f)
  let bandLabel (j : J) : A := some (.inr j)
  obtain ⟨dispatch,wideBody,bandBody,linked⟩ := link label bandLabel
  let outer : A → Pr A Z Q prime U
    | none => dispatch
    | some (.inl f) => wideBody f
    | some (.inr j) => bandBody j
  have run := linked outer none rfl (fun _ => rfl) (fun _ => rfl)
  have headers : moveSeedHeaders r fields cut = caller ∘ rowHeaders := by
    funext j
    fin_cases j <;> rfl
  refine ⟨Z,A,outer,none,base,out,D,R,?_⟩
  dsimp only [MoveRowCall]
  rw [← headers,suffixRange rowT N]
  apply run
  intro k j
  have mappedHeader : moveSeedHeaders r fields cut j = embed (moveSeedHeaders r₀ f₀ 38 j) := by
    fin_cases j <;> rfl
  exact mappedHeader ▸ away k _

end IntegerMultBounds.MathlibTM2.M6.BitNode
