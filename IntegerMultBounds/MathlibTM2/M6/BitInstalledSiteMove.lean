module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledRowSites
public import IntegerMultBounds.MathlibTM2.M6.BitParentControlSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

-- The whole-host RowMoveReady stock estimate is available at 8fe39eef.

/-- Split a scheduled MOVE, call the fixed dispatcher, then merge its returned rows. -/
theorem installedSiteMoveSplit {U P : Type} {T Q : ℕ}
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (fixed : Fin rowT ↪ Fin T) (returned : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (unique : slots.Nodup) (entry route : P)
    (fixedOff : ∀ i j, fixed i ≠ base j) (returnedOff : ∀ i j, returned i ≠ base j)
    (auxOff : ∀ i j, aux i ≠ base j)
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
    ∃ code : Pr P T Q prime U, ∀ host : P → Pr P T Q prime U,
      InstalledRowSite host entry route fixed returned (rowFan.trans base) out (base ∘ rowHeaders) aux slots →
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
      (∀ j, S.L (fixed j) = [] ∧ S.R (fixed j) = []) → (∀ j, S.L (returned j) = [] ∧ S.R (returned j) = []) →
      (∀ j, S.L (out j) = [] ∧ S.R (out j) = []) → S.R (aux 0) = [] → S.R (aux 1) = [] →
      ∀ price, MoveRowRun host (.call entry) fixed returned c price →
      ∀ rate, tapeCharge cleanupWeight slots S ≤ rate*p.cells →
      cleanupWeight (S.L payload) (S.R payload) ≤ rate*p.cells →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+((prime+9)*(rate+2000000000)+3*rate+2100000000+4*rowT)*p.cells) ∧
        RecordPayload payload (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        (F.L payload).length+(F.R payload).length ≤ 298*p.cells ∧
        ∀ j, j ∉ Set.range base → j ∉ Set.range out → F.L j = S.L j ∧ F.R j = S.R j := by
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
  refine ⟨((stateMapProg id id Empty.elim prep).seq (.call route)).seq (stateMapProg id id Empty.elim merge),?_⟩
  intro host installed p c child x u S data left free tl tr br empty clock radix middle fresh inherited cutoff record mass fixedFree returnedFree outFree ht hs price worker rate savedBound payloadBound
  let copyFee := 142081*(8*c.cells+6)+1+(11+(10*c.cells.size+22))
  let fee := copyFee+(133*142080+65+142)*c.cells+(price+1+(prime+9)*(tapeCharge cleanupWeight slots S+2000000000*p.cells))+copyFee+4*(rowT+(142081+2))+1+2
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
  let privateTape := fun j => j ∉ Set.range base
  let keep := fun j => j ∉ Set.range base ∧ j ∉ Set.range out
  have split := (run host (.call route) p c child x u S data left free tl tr br empty clock radix middle fresh
    inherited cutoff headerOff privateTape
    (fun j hj => ⟨fun k eq => hj ⟨_,eq⟩,fun eq => hj ⟨_,eq.symm⟩,fun k eq => hj ⟨_,eq.symm⟩⟩)
    _ stock fee).1 keep (fun _ h => h.1)
  obtain ⟨z,F,n,exec,user,cost,result,size,restored⟩ := split (by
    intro rows a D quiet growth _ packed words clockAt cutAt clear
    have blankAt {j} (off : ∀ i, j ≠ base i) : D.L j = S.L j ∧ D.R j = S.R j :=
      quiet j (fun ⟨i,e⟩ => off i e.symm)
    have blank {j} (off : ∀ i, j ≠ base i) (h : S.L j = [] ∧ S.R j = []) :=
      And.intro ((blankAt off).1.trans h.1) ((blankAt off).2.trans h.2)
    obtain ⟨b,G,t,y,exec,user,bill,answer,effect,frame⟩ := installed c price worker rows a D packed
      (fun j => blank (fixedOff j) (fixedFree j)) (fun j => blank (returnedOff j) (returnedFree j))
      (fun j => blank (fun i => (apart i j).symm) (outFree j))
      ((blankAt (auxOff 0)).2.trans ht) ((blankAt (auxOff 1)).2.trans hs) (headers ▸ words)
    refine ⟨b,G,t,exec,user,?_,⟨y,answer,effect⟩,fun j h => frame j h.2⟩
    intro js nd
    apply (bill js nd).trans
    dsimp only [fee,copyFee]
    gcongr
    exact growth slots unique)
  have ratio : c.cells*142080 = p.cells := by rw [c.cells_share,child,scheduledChildVolume]
  have positive : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have bits : c.cells.size ≤ c.cells := Nat.size_le.mpr Nat.lt_two_pow_self
  have localBill : 2*copyFee+(133*142080+65+142)*c.cells+4*(rowT+(142081+2))+4+
      2000000000*p.cells ≤ (2100000000+4*rowT)*p.cells := by
    dsimp only [copyFee]
    have fixedCost := Nat.mul_le_mul_left (4*rowT) positive
    rw [Nat.add_mul 2100000000]
    omega
  have savedCost := Nat.mul_le_mul_left (prime+9)
    (Nat.add_le_add_right savedBound (2000000000*p.cells))
  refine ⟨z,F,n,exec,user,?_,result,size,fun j hb ho => restored j ⟨hb,ho⟩ ?_⟩
  · intro js nd
    apply (cost js nd).trans
    apply Nat.add_le_add_left
    dsimp only [fee]
    ring_nf at localBill savedCost payloadBound ⊢
    omega
  intro k eq
  have outside : ∀ l, rowMergeBank base out apart l ≠ j := by
    refine Fin.addCases (Fin.addCases (Fin.addCases ?_ ?_) ?_) ?_
    all_goals
      intro i h
      simp only [rowMergeBank,returnedMergeBank,Function.Embedding.coeFn_mk,Fin.addCases_left,
        Fin.addCases_right,childReturnFan_owner,childReturnFan_control,Function.Embedding.trans_apply] at h
      first | exact hb ⟨_,h⟩ | exact ho ⟨_,h⟩
  exact outside k eq

/-- Live caller state at a MOVE site immediately before its recursive split. -/
structure SiteMoveReady {T : ℕ} (base fixed : Fin rowT ↪ Fin T)
    (out returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T))
    (p : CutoffNodeInput) (rate : ℕ) (S : Stacks T prime) (parent : Stacks rowT prime) : Prop where
  controls : MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
    rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent
  empty : ∀ k, (∀ h, rowParentHeaders h ≠ k) → parent.L k = [] ∧ parent.R k = []
  loaded : ∀ k, k ≠ rowSource → S.L (base k) = parent.L k ∧ S.R (base k) = parent.R k
  payload : cleanupWeight (S.L (base rowSource)) (S.R (base rowSource)) ≤ rate*p.cells
  exterior : ∀ k ∈ slots, k ∉ Set.range base → cleanupWeight (S.L k) (S.R k) ≤ rate*p.cells
  fixedFree : ∀ k, S.L (fixed k) = [] ∧ S.R (fixed k) = []
  returnedFree : ∀ k, S.L (returned k) = [] ∧ S.R (returned k) = []
  outFree : ∀ k, S.L (out k) = [] ∧ S.R (out k) = []
  tmp : S.R (aux 0) = []
  saved : S.R (aux 1) = []

theorem SiteMoveReady.controlsAtSite {T p rate base fixed out returned aux slots S parent}
    (ready : @SiteMoveReady T base fixed out returned aux slots p rate S parent) :
    MoveControls p ((Fin.castLEEmb (Nat.le_succ 38)).trans rowRegisters) rowDirectory
      (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) := by
  apply ready.controls.restore
  intro j mem
  apply ready.loaded
  rintro rfl
  exact (by decide : rowSource ∉ parentMoveReset
    ((Fin.castLEEmb (Nat.le_succ 38)).trans rowRegisters) rowDirectory
    (rowRegisters 38) rowCounters rowTemp rowBuffer) mem

theorem SiteMoveReady.privateBlank {T p rate base fixed out returned aux slots S parent}
    (ready : @SiteMoveReady T base fixed out returned aux slots p rate S parent)
    (j : Fin rowT) (src : j ≠ rowSource) (off : ∀ h, rowParentHeaders h ≠ j) :
    S.L (base j) = [] ∧ S.R (base j) = [] := by
  obtain ⟨l,r⟩ := ready.loaded j src
  obtain ⟨hl,hr⟩ := ready.empty j off
  exact ⟨l.trans hl,r.trans hr⟩

/-- A saved set of private tapes can be cleared at its entry stock rate. -/
theorem SiteMoveReady.workStock {T p rate base fixed out returned aux slots S parent}
    (ready : @SiteMoveReady T base fixed out returned aux slots p rate S parent)
    (large : 600 ≤ rate) (work : List (Fin T)) (covers : ∀ k ∈ work, k ∉ Set.range base → k ∈ slots ∨ k ∈ Set.range fixed ∨ k ∈ Set.range returned) :
    tapeCharge cleanupWeight work S ≤ work.length*(rate*p.cells) := by
  have positive : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have rateBound := Nat.mul_le_mul_left rate positive
  have saved := ready.controlsAtSite.savedStock base work (rate*p.cells) (fun k hk off => by
    by_cases inside : k ∈ Set.range base
    · obtain ⟨j,rfl⟩ := inside
      by_cases src : j = rowSource
      · exact src ▸ ready.payload
      obtain ⟨l,r⟩ := ready.privateBlank j src (fun h eq => off h (congrArg base eq))
      simp only [l,r,cleanupWeight,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
      omega
    · rcases covers k hk inside with saved | ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact ready.exterior k saved inside
      · obtain ⟨l,r⟩ := ready.fixedFree j
        simp only [l,r,cleanupWeight,List.length_nil,Nat.mul_zero,Nat.zero_add]
        omega
      · obtain ⟨l,r⟩ := ready.returnedFree j
        simp only [l,r,cleanupWeight,List.length_nil,Nat.mul_zero,Nat.zero_add]
        omega)
  simpa only [max_eq_right (Nat.mul_le_mul_right p.cells large)] using saved

/-- Execution contract for a seeded MOVE calling the common recursive entry. -/
def SeededSiteMove {U P : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (entry : P) (base fixed : Fin rowT ↪ Fin T)
    (out returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T))
    (i : Fin nodeChildren5.length) (rate overhead : ℕ) : Prop :=
      ∀ (p c : CutoffNodeInput) (child : c.node = scheduledChild prime p.node i),
      c.root = p.root → c.cutoff = p.cutoff →
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks T prime),
      RecordPayload (base rowSource) (fun _ => blank) 0 x S →
      ∀ parent : Stacks rowT prime,
      SiteMoveReady base fixed out returned aux slots p rate S parent →
      ∀ price, MoveRowRun host (.call entry) fixed returned c price →
      let record := packedDescriptor c.node.width (CopyChildLayout.spectators c.node)
      let mass : volume prime record = p.cells := by
        rw [← scheduledChildVolume p i, ← child]
        simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
        ring
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+overhead*p.cells) ∧
        RecordPayload (base rowSource) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        (F.L (base rowSource)).length+(F.R (base rowSource)).length ≤ 298*p.cells ∧
        ∀ j, j ∉ Set.range base → j ∉ Set.range out → F.L j = S.L j ∧ F.R j = S.R j

/-- A wide node calls the child at the scheduled index using width induction
on the same dispatcher and charges exactly its cutoff-tree budget. -/
theorem SeededSiteMove.wide {U P : Type} {T Q : ℕ} {host : P → Pr P T Q prime U}
    {code entry base fixed out returned aux slots i rate overhead}
    (move : SeededSiteMove host code entry base fixed out returned aux slots i rate overhead)
    (p : CutoffNodeInput) (blocks : ℕ) (pos : p.root.Positive)
    (rows : 142080^(p.depth+1) ∣ p.root.rows) (label : p.root.beforeH = blocks*prime^(64*p.root.width))
    (wide : 64*p.cutoff < 49*(p.w+1)) (D R : ℝ)
    (smaller : ∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) :
    ∃ op : BandMoveAt p (fun _ => True), op.index = i ∧
      ∀ x u S parent, RecordPayload (base rowSource) (fun _ => blank) 0 x S →
        SiteMoveReady base fixed out returned aux slots p rate S parent →
        ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
            (scheduledChild prime p.node i)+overhead*p.cells) ∧
          RecordPayload (base rowSource) (fun _ => blank) 0 (op.apply x) F ∧
          (F.L (base rowSource)).length+(F.R (base rowSource)).length ≤ 298*p.cells ∧
          ∀ j, j ∉ Set.range base → j ∉ Set.range out → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨op,atIndex⟩ := BandMoveAt.atIndex (eligible := fun _ => True) p blocks pos rows label i
    (wideChildActive p i wide) trivial
  have node : op.child.node = scheduledChild prime p.node i := atIndex ▸ op.node
  have call := scheduledChildCallOfSmaller pos rows label smaller i op.child node op.root op.depth
    (atIndex ▸ op.path) op.cutoff op.active
  refine ⟨op,atIndex,?_⟩
  intro x u S parent data ready
  obtain ⟨z,F,n,exec,user,bill,result,size,frame⟩ :=
    move p op.child node op.root op.cutoff x u S data parent ready _ call
  exact ⟨z,F,n,exec,user,bill,op.castOutput x _ _ result,size,frame⟩

noncomputable def siteMoveRate (slots rate : ℕ) : ℕ :=
  let frameRate := (slots+1)*rate
  (prime+9)*(frameRate+2000000000)+3*frameRate+2100000000+4*rowT

/-- The compiled MOVE is independent of the caller's stock estimate. -/
def SiteMoveRun {U P : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (entry : P) (base fixed : Fin rowT ↪ Fin T)
    (out returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T))
    (i : Fin nodeChildren5.length) : Prop :=
  ∀ rate, 600 ≤ rate → SeededSiteMove host code entry base fixed out returned aux slots i rate
    (siteMoveRate slots.length rate)

/-- Run the shared recursive entry from a prepared row worker. Its directory,
payload, and saved frame contribute only a fixed rate per parent cell. -/
theorem installedSeededSiteMove {U P : Type} {T Q : ℕ}
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (fixed : Fin rowT ↪ Fin T) (returned : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (unique : slots.Nodup) (entry route : P)
    (fixedOff : ∀ i j, fixed i ≠ base j) (returnedOff : ∀ i j, returned i ≠ base j)
    (auxOff : ∀ i j, aux i ≠ base j) (i : Fin nodeChildren5.length)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    ∃ code : Pr P T Q prime U, ∀ host : P → Pr P T Q prime U,
      InstalledRowSite host entry route fixed returned (rowFan.trans base) out (base ∘ rowHeaders) aux slots →
      SiteMoveRun host code entry base fixed out returned aux slots i := by
  obtain ⟨code,run⟩ := installedSiteMoveSplit (U := U) base out apart fixed returned aux slots unique
    entry route fixedOff returnedOff auxOff i capacity
  refine ⟨code,?_⟩
  intro host site rate large
  let frameRate := (slots.length+1)*rate
  intro p c child root cutoff x u S data parent ready price worker record mass
  have ctrl := ready.controlsAtSite
  have outsideSmall (j : Fin (intervalSplitTapes+1)) (k : Fin 57) : rowSmall k ≠ rowSplit j := by
    intro eq
    have h := congrArg Fin.val eq
    change k.val = 57+j.val at h
    omega
  have bank j := ready.privateBlank (rowSplit j) (outsideSmall j 56).symm (fun h => by
    fin_cases h <;> apply outsideSmall)
  have scratch := ctrl.scratch
  have tmp := scratch rowTemp (by simp [parentMoveScratch])
  have buf := scratch rowBuffer (by simp [parentMoveScratch])
  have saved := ready.workStock large slots (fun _ hk _ => Or.inl hk)
  have scale : rate*p.cells ≤ frameRate*p.cells := by
    dsimp [frameRate]
    rw [Nat.succ_mul,Nat.add_mul]
    omega
  apply run host site p c child x u S data (fun j => (bank j).1) (fun j => (bank j).2)
    tmp.1 tmp.2 buf.2 _ ctrl.clock ctrl.radix ctrl.middle _ ctrl.inherited
    (root ▸ cutoff ▸ ctrl.stop) ready.fixedFree ready.returnedFree ready.outFree ready.tmp ready.saved
    price worker frameRate _ (ready.payload.trans scale)
  · intro j
    exact (scratch _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))).2
  · intro j hj
    let k : Fin 35 := ⟨j.val-3,by omega⟩
    have eq : k.natAdd 3 = j := Fin.ext (by change 3+(j.val-3) = j.val; omega)
    exact (scratch _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k,congrArg _ eq⟩))).2
  · dsimp [frameRate]
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
    omega

/-- Compile all scheduled MOVE sites against one recursive table. Both node branches
can use the compiled programs, so their definitions may be chosen after installation. -/
theorem installScheduledMoves {I W U : Type} {T Q : ℕ}
    (site : I → Fin rowT ↪ Fin T) (result : I → Fin (142081+2) ↪ Fin T)
    (apart : ∀ i j k, site i j ≠ result i k) (index : I → Fin nodeChildren5.length)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    let B := rowT+((142081+2)+2)
    let caller := Fin.castAddEmb B (n := T)
    let privateBank := Fin.natAddEmb T (m := B)
    let fixed := (Fin.castAddEmb ((142081+2)+2) (n := rowT)).trans privateBank
    let rest := (Fin.natAddEmb rowT (m := (142081+2)+2)).trans privateBank
    let returned := (Fin.castAddEmb 2 (n := 142081+2)).trans rest
    let aux := (Fin.natAddEmb (142081+2) (m := 2)).trans rest
    ∃ (k : ℕ) (ports : Fin k ↪ Fin (T+B)),
    (∀ j, j ∈ frameSlots ports ↔ j ∉ Set.range fixed ∧ j ∉ Set.range returned) ∧
    let Label := Option ((I ⊕ W) ⊕ (Fin k × Bool))
    let Prog := Pr Label (T+B) Q prime U
    let slots := frameSlots ports
    let frame := fun f : Fin k × Bool => some (Sum.inr f) (α := (I ⊕ W) ⊕ (Fin k × Bool))
    let child : Prog := ((.call none) : Prog).seq (clearWorkTapes slots)
    ∃ (routes moves : I → Prog), ∀ (wide band : Prog) (workers : W → Prog),
    let host : Label → Prog := fun l => l.elim (recursiveBandDispatch (rowCompare.trans fixed) wide band)
      (Sum.elim (Sum.elim routes workers) (frameProcedure ports frame child))
    ∀ i, SiteMoveRun host (moves i) none ((site i).trans caller) fixed ((result i).trans caller)
      returned aux slots (index i) := by
  intro B caller privateBank fixed rest returned aux
  obtain ⟨k,ports,covers,install⟩ := installRowSites (U := U) (W := W) (Q := Q) site result
  refine ⟨k,ports,covers,?_⟩
  intro Label Prog slots frame child
  obtain ⟨routes,routed⟩ := install
  have exterior (j : Fin B) (l : Fin T) : privateBank j ≠ caller l := by
    intro eq
    have h := congrArg Fin.val eq
    change T+j.val = l.val at h
    omega
  have compile (i : I) := installedSeededSiteMove (U := U)
    ((site i).trans caller) ((result i).trans caller) (fun j k => caller.injective.ne (apart i j k))
    fixed returned aux slots (frameSlots_nodup ports) (none : Label) (some (.inl (.inl i)))
    (fun _ _ => exterior _ _) (fun _ _ => exterior _ _) (fun _ _ => exterior _ _)
    (index i) capacity
  refine ⟨routes,fun i => (compile i).choose,?_⟩
  exact fun wide band workers i => (compile i).choose_spec _ (routed wide band workers i)

end IntegerMultBounds.MathlibTM2.M6.BitNode
