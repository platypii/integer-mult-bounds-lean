module

public import IntegerMultBounds.MathlibTM2.M6.BitHeaderRowCall
public import IntegerMultBounds.MathlibTM2.M6.BitScheduledMoveSeedHeaders
public import IntegerMultBounds.MathlibTM2.M6.BitSuspendedMove
public import IntegerMultBounds.MathlibTM2.Host.StateTransport
public import IntegerMultBounds.MathlibTM2.M6.BitScheduledSeededRows

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

private theorem ParentStageWords.offFrame {T V : ℕ} {fan : Fin (142081+2) ↪ Fin T}
    {slots : List (Fin T)} (apart : ∀ i, fan i ∉ slots) {S : Stacks T prime} (saved : Stacks T prime)
    {x : Fin 142081 → Fin V → ZMod 2}
    (rows : ParentStageWords (fun i => fan (i.castAdd 2)) fan V x S) :
    ParentStageWords (fun i => fan (i.castAdd 2)) fan V x (replaceBank slots S saved) := by
  refine ⟨fun i => ?_,fun i => ?_,fun j z => ?_⟩
  · simpa [replaceBank,apart] using rows.left i
  · simpa [replaceBank,apart] using rows.right i
  · simpa [replaceBank,apart] using rows.controls j z

/-- Suspend occupied caller tapes at the recursive row call. Its returned rows
survive the unwind, and only the saved tapes incur the frame surcharge. -/
theorem HeaderRowRunFrom.suspend {P U : Type} {T Q : ℕ} {body : P → Pr P T Q prime U}
    {child entry : Pr P T Q prime U} {slots : List (Fin T)} (distinct : slots.Nodup)
    (installed : SuspendedBank body (child.seq (clearWorkTapes slots)) slots entry)
    {src dst : Fin (142081+2) ↪ Fin T} {headers : Fin 12 → Fin T} {cmp : Fin 10 ↪ Fin T}
    {ready : Stacks T prime → Prop} {c : CutoffNodeInput} {price : ℕ}
    (run : HeaderRowRunFrom body child src dst headers cmp ready c price)
    (inputOff : ∀ i, src i ∉ slots) (outputOff : ∀ i, dst i ∉ slots)
    (headersOff : ∀ i, headers i ∉ slots) (cmpOff : ∀ i, cmp i ∉ slots)
    (x : Fin 142081 → Fin c.cells → ZMod 2) (v : HS T Q prime U) (S : Stacks T prime)
    (free : ready (clearSlots slots S))
    (rows : ParentStageWords (fun i => src (i.castAdd 2)) src c.cells x S)
    (words : ∀ j, S.R (headers j) = nodeSeedWords c j)
    (clock : (S.R (cmp 0)).length = c.w) (cut : S.R (cmp 1) = binSyms c.root.width.size c.cutoff)
    (empty : ∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []) :
    ∃ z F n, Exec body entry (mk v S) n (mk z F) ∧ z.user = v.user ∧
      CleanupBound S F n (price+4*slots.length+1+
        (prime+8)*(slots.map (fun j => (S.L j).length+(S.R j).length+2)).sum) ∧
      (∃ y, ParentStageWords (fun i => dst (i.castAdd 2)) dst c.cells y F ∧ packedChildOutput (c.w+1) c.cells x y) ∧
      ∀ j ∈ slots, F.L j = S.L j ∧ F.R j = S.R j := by
  let post := fun F => ∃ y, ParentStageWords (fun i => dst (i.castAdd 2)) dst c.cells y F ∧
    packedChildOutput (c.w+1) c.cells x y
  obtain ⟨z,F,n,exec,same,bill,D,⟨y,result,effect⟩,rfl⟩ := SuspendedBank.runWithCleanup body child entry
    slots distinct installed v S price post (by
      intro u
      apply run x u (clearSlots slots S)
      · exact free
      · exact rows.offFrame inputOff _
      · intro j; simpa [clearSlots,replaceBank,headersOff] using words j
      · simpa [clearSlots,replaceBank,cmpOff] using clock
      · simpa [clearSlots,replaceBank,cmpOff] using cut
      · intro j hj; simpa [clearSlots,replaceBank,cmpOff] using empty j hj)
  exact ⟨z,_,n,exec,same,bill,⟨y,result.offFrame outputOff S,effect⟩,fun j hj => by simp [replaceBank,hj]⟩

def moveControlPorts {T : ℕ} (fan : Fin (142081+2) ↪ Fin T) (ret : Fin 3 ↪ Fin T) :=
  List.ofFn ret.toFun ++ List.ofFn (fun j : Fin 2 => fan (j.natAdd 142081))

/-- The splitter clears its three return tapes and bounds both fan counters. -/
def MoveControlBound {T : ℕ} (fan : Fin (142081+2) ↪ Fin T) (ret : Fin 3 ↪ Fin T)
    (V : ℕ) (S : Stacks T prime) : Prop :=
  tapeCharge cleanupWeight (moveControlPorts fan ret) S ≤ 12+2*(4*(301*(V*142080)+2)+4)

private theorem splitControlBound {T V : ℕ} (bank : Fin (intervalSplitTapes+1) ↪ Fin T) (S : Stacks T prime)
    (blank : ∀ j, (∀ i, ((withHelperPort (intervalOwners 142080)).trans bank) i ≠ bank j) →
      S.L (bank j) = [] ∧ S.R (bank j) = [])
    (space : ∀ j, (S.L (bank j)).length+(S.R (bank j)).length ≤ 301*(V*142080)+2) :
    MoveControlBound ((withHelperPort (intervalOwners 142080)).trans bank) (moveReturnPorts.trans bank) V S := by
  let weight := fun i => cleanupWeight (S.L (bank i)) (S.R (bank i))
  have unused (i : Fin 3) : weight (moveReturnPorts i) = 4 := by
    have clear := blank _ (fun j => bank.injective.ne (moveReturnPorts_disjoint i j).symm)
    simp [weight,cleanupWeight,clear]
  have counter (j : Fin 2) : weight ((withHelperPort (intervalOwners 142080)) (j.natAdd 142081)) ≤
      4*(301*(V*142080)+2)+4 := by
    have h := space ((withHelperPort (intervalOwners 142080)) (j.natAdd 142081))
    dsimp only [weight,cleanupWeight]
    omega
  unfold MoveControlBound moveControlPorts tapeCharge
  simp only [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn]
  change (∑ i, weight (moveReturnPorts i)) + (∑ j : Fin 2,
    weight ((withHelperPort (intervalOwners 142080)) (j.natAdd 142081))) ≤ _
  simp only [unused,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Fin.sum_univ_two]
  have h₀ := counter 0
  have h₁ := counter 1
  omega

private theorem mergedTranspose {T m N : ℕ} (port : Fin T) (F : Stacks T prime) (atom W : ℕ)
    (cells : volume prime (packedDescriptor (64*atom) W) = m) (size : m*142080 = N)
    (x : Fin N → ZMod 2) (y : Fin 142081 → Fin m → ZMod 2) :
    let wide := packedDescriptor (64*atom) (W*142080)
    let mass : volume prime wide = N := by rw [← size, ← cells]; simp [wide,volume,packedDescriptor,Nat.mul_assoc]
    packedChildOutput atom m (Fin.lastCases (fun _ => 0) (fun row j => x ((finProdFinEquiv (j,row)).cast size))) y →
    RecordPayload port (fun _ => blank) 0
      (fun k : Fin (m*142080) => let q := finProdFinEquiv.symm k; y q.2.castSucc q.1) F →
    RecordPayload port (fun _ => blank) 0
      (Shared50RecursiveNodeRows.transpose (one_dvd wide.rows) (fun j => x (j.cast mass))) F := by
  intro wide mass
  subst m
  subst N
  exact packedMovePayload atom W port F (fun j => x (j.cast mass)) y

/-- Build the scheduled child's headers and split its serialized parent record.
Call the shared dispatcher on the packed rows and all twelve child headers,
then merge the returned rows into one represented word. -/
theorem scheduledMoveSplit {U : Type} {T Q : ℕ}
    (regs : Fin 39 ↪ Fin T) (fields : Fin 6 → Fin T) (count : Fin 9 ↪ Fin T)
    (bank : Fin (intervalSplitTapes+1) ↪ Fin T) (payload tmp buf : Fin T)
    (dst : Fin (142081+2) ↪ Fin T) (saved : Fin 3 ↪ Fin T)
    (disjoint : ∀ j k, saved j ≠ childReturnFan dst k)
    (i : Fin nodeChildren5.length) :
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let cmp := moveComparePorts.trans regs
    let fan := (withHelperPort (intervalOwners 142080)).trans bank
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∃ prep merge : Pr Empty T Q prime U, ∀ {P : Type} (host : P → Pr P T Q prime U) (childCode : Pr P T Q prime U),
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
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let record := packedDescriptor c.node.width (CopyChildLayout.spectators c.node)
      let mass : volume prime record = p.cells := by
        rw [← scheduledChildVolume p i, ← child]
        simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
        ring
      ∀ (privateTape : Fin T → Prop),
      (∀ j, privateTape j → (∀ k, bank k ≠ j) ∧ j ≠ count 2 ∧ ∀ k, j ≠ regs k) →
      ∀ bound, (∀ j, cleanupWeight (S.L (saved j)) (S.R (saved j)) ≤ bound) →
      let execute := fun (code : Pr P T Q prime U) (budget : ℕ) (keep : Fin T → Prop) =>
        ∃ z F n, Exec host (((stateMapProg id id Empty.elim prep).seq code).seq (stateMapProg id id Empty.elim merge)) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (budget+2000000000*p.cells+3*bound) ∧
        RecordPayload (saved 0) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        (F.L (saved 0)).length + (F.R (saved 0)).length ≤ 298*p.cells ∧
        ∀ j, keep j → (∀ k, returnedMergeBank saved (childReturnFan dst) disjoint k ≠ j) →
          F.L j = S.L j ∧ F.R j = S.R j
      ∀ price,
      (∀ keep : Fin T → Prop, (∀ j, keep j → privateTape j) →
        (∀ (rows : Fin 142081 → Fin c.cells → ZMod 2) a D,
          (∀ j, privateTape j → D.L j = S.L j ∧ D.R j = S.R j) →
          (∀ js : List (Fin T), js.Nodup → tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+2000000000*p.cells) →
          MoveControlBound fan (moveReturnPorts.trans bank) c.cells D →
          ParentStageWords (fun j => fan (j.castAdd 2)) fan c.cells rows D →
          (∀ j, D.R (moveSeedHeaders r fields cut j) = nodeSeedWords c j) →
          (D.R (cmp 0)).length = c.w → D.R (cmp 1) = binSyms c.root.width.size c.cutoff →
          (∀ j : Fin 10, 2 ≤ j.val → D.R (cmp j) = []) →
          ∃ b G n, Exec host childCode (mk a D) n (mk b G) ∧ b.user = a.user ∧
            CleanupBound D G n price ∧
            (∃ out, ParentStageWords (fun j => dst (j.castAdd 2)) dst c.cells out G ∧
              packedChildOutput (c.w+1) c.cells rows out) ∧
            ∀ j, keep j → G.L j = D.L j ∧ G.R j = D.R j) →
        execute childCode price keep) ∧
      (∀ {k : ℕ} (frame : Fin k ↪ Fin T),
        let slots := frameSlots frame
        let cleared := childCode.seq (clearWorkTapes slots)
        ∀ entry, SuspendedBank host cleared slots entry →
        (∀ j ∈ slots, privateTape j) → (∀ j, dst j ∉ slots) →
        (∀ j, moveSeedHeaders r fields cut j ∉ slots) →
        (∀ j, privateTape j → j ∉ slots → S.L j = [] ∧ S.R j = []) →
        HeaderRowRunFrom host childCode fan dst (moveSeedHeaders r fields cut) cmp
          (fun F => (∀ j, privateTape j → F.L j = [] ∧ F.R j = []) ∧
            MoveControlBound fan (moveReturnPorts.trans bank) c.cells F) c price →
        execute entry
          (price+4*slots.length+1+(prime+8)*(slots.map
            (fun j => (S.L j).length+(S.R j).length+2)).sum) (fun j => j ∈ slots)) ∧
      (∀ {V H : ℕ} (parentFan : Fin (142081+2) ↪ Fin H) (ret : Fin 3 ↪ Fin H)
        (apart : ∀ a b, ret a ≠ parentFan b) (place : Fin H ↪ Fin T) (y : Fin 142081 → Fin V → ZMod 2),
        ParentStageWords (fun j => place (parentFan (j.castAdd 2))) (parentFan.trans place) V y S →
        MoveControlBound (parentFan.trans place) (ret.trans place) V S →
        let slots := frameSlots (moveFramePorts parentFan ret apart place)
        let cleared := childCode.seq (clearWorkTapes slots)
        ∀ label : Fin (3+(142081+2)) × Bool → P,
        (∀ f, host (label f) = frameProcedure (moveFramePorts parentFan ret apart place) label cleared f) →
        (∀ j ∈ slots, privateTape j) → (∀ k, dst k ∉ slots) →
        (∀ k, moveSeedHeaders r fields cut k ∉ slots) →
        (∀ j, privateTape j → j ∉ slots → S.L j = [] ∧ S.R j = []) →
        HeaderRowRunFrom host childCode fan dst (moveSeedHeaders r fields cut) cmp
          (fun F => (∀ j, privateTape j → F.L j = [] ∧ F.R j = []) ∧
            MoveControlBound fan (moveReturnPorts.trans bank) c.cells F) c price →
        execute (frameEntry label cleared _ le_rfl) (price+4*(3+(142081+2))+1+(prime+8)*
          (142081*(V+2)+(12+2*(4*(301*(V*142080)+2)+4)))) (fun j => j ∈ slots)) := by
  intro r cut cmp fan fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadCount payloadOff apart copyPorts capacity
  have cutOff (k : Fin 38) : cut ≠ r k := regs.injective.ne (by intro eq; have := congrArg Fin.val eq; change 38 = k.val at this; omega)
  let empty : Empty → Pr Empty T Q prime U := Empty.elim
  obtain ⟨headers,prepare⟩ := scheduledMovePayloadHeaders empty r fields cut payload tmp count apart
    fieldsOff cutOff (fun k => countOff _) inheritedOff (countOff _).symm i
  obtain ⟨pack,split⟩ := exactSplitEntry empty bank tmp buf tmpOff bufOff distinct capacity
  let ports := returnedMergeBank saved (childReturnFan dst) disjoint
  obtain ⟨merge,finish⟩ := placedChargedMergeReturn empty ports capacity
  let prep := (headers.seq (loadCompactWord payload tmp (bank (Fin.succ 0)))).seq pack
  refine ⟨prep,merge,?_⟩
  intro P host childCode p c child x u S data left free tl tr br countBlank clock radix middle fresh inherited cutoff headersOff record mass privateTape outside bound stock execute price
  have size : c.cells*142080 = p.cells := by rw [c.cells_share,child,scheduledChildVolume]
  have pos : 0 < c.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos c.idlePositive (by decide))
  obtain ⟨v,D,a,prep,user,headerCost,words,frame⟩ := prepare p c child u S x data tl tr countBlank clock radix middle fresh inherited cutoff
  have same j (h : j ≠ count 2) (off : ∀ k, j ≠ regs k) := frame j (by
    intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · exact h eq
    · obtain ⟨k,_,eq⟩ := List.mem_map.mp mem
      exact off _ eq.symm)
  have keep j := same _ (bankCount j) (bankOff j)
  have t := same tmp tmpCount (fun k => (temps k).1)
  have b := same buf bufCount (fun k => (temps k).2)
  let dest := bank (Fin.succ 0)
  let y := fun j => x (Fin.cast size j)
  have src := same payload payloadCount payloadOff
  have reads : WordAtZero y (D.L payload) (D.R payload) := by
    rw [src.1,src.2]
    have original : WordAtZero x (S.L payload) (S.R payload) := by
      intro k
      rw [← encodedOwnerCell]
      simpa only [sub_zero,List.map_ofFn] using data k
    have castWord {a b : ℕ} (h : a = b) (f : Fin b → ZMod 2) (L R) :
        WordAtZero f L R → WordAtZero (fun j => f (Fin.cast h j)) L R := by subst b; exact id
    exact castWord size x _ _ original
  obtain ⟨w,wu,copy⟩ := loadCompactWord_exec empty payload tmp dest copyPorts y v D reads
    (t.1.trans tl) (t.2.trans tr)
  rw [(keep _).2.trans (free _),List.append_nil] at copy
  let E := {D with R := Function.update D.R dest (List.ofFn fun j => SparseRoleCircuit.encode (y j))}
  have unchanged j (ne : j ≠ dest) : E.R j = D.R j := Function.update_of_ne ne ..
  obtain ⟨z,F,n,exec,zu,splitCost,rows,unused,space,rest⟩ := split pos y w E
    (Function.update_self ..) (fun j => (keep j).1.trans (left j))
    (fun j ne => (unchanged _ (bank.injective.ne ne)).trans ((keep j).2.trans (free j)))
    (t.1.trans tl) ((unchanged _ (tmpOff _).symm).trans (t.2.trans tr))
    ((unchanged _ (bufOff _).symm).trans (b.2.trans br))
  obtain ⟨width,cutAt,clear⟩ := moveCompareHeaders regs fields (count 2) c S D words frame (fun k => countOff _) fresh
  have kept j := ((rest (cmp j) (fun k => bankOff k _)).2).trans (unchanged _ (bankOff _ _).symm)
  rw [size] at splitCost
  norm_num [intervalSplitTapes] at splitCost
  have allHeaders j := ((rest _ (fun k => headersOff k j)).2.trans
    (unchanged _ (headersOff _ j).symm)).trans (words j)
  have unchangedFrame j (hj : privateTape j) : F.L j = S.L j ∧ F.R j = S.R j := by
    obtain ⟨off,countOff,regsOff⟩ := outside j hj
    have kept := same j countOff regsOff
    exact ⟨(rest j off).1.trans kept.1,
      (rest j off).2.trans ((unchanged j (off _).symm).trans kept.2)⟩
  have clockAt := (congrArg List.length (kept 0)).trans width
  have cutWord := (kept 1).trans cutAt
  have emptyAt (j : Fin 10) (hj : 2 ≤ j.val) := (kept j).trans (clear j hj)
  let extra := 4*(301*p.cells+2)+4
  have growth (js : List (Fin T)) (nd : js.Nodup) : 0+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+(intervalSplitTapes+1)*extra :=
     placedCleanup_cost_le bank D F cleanupWeight 0 ((intervalSplitTapes+1)*extra)
    (fun j off => ⟨(rest j off).1,((rest j off).2).trans (unchanged _ (off _).symm)⟩) (by
      intro is unique
      have each (j : Fin (intervalSplitTapes+1)) (_ : j ∈ is) :
          cleanupWeight (F.L (bank j)) (F.R (bank j)) ≤ extra := by
        have bound := space j
        rw [size] at bound
        dsimp [cleanupWeight,extra]
        omega
      have total := List.sum_le_sum each
      simp only [List.map_const',List.sum_replicate_nat] at total
      have length : is.length ≤ intervalSplitTapes+1 := by simpa using unique.length_le_card
      rw [Nat.zero_add]
      exact (total.trans (Nat.mul_le_mul_right extra length)).trans (Nat.le_add_left ..)) js nd
  have preparedStock (js : List (Fin T)) (nd : js.Nodup) :
      tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+2000000000*p.cells := by
    have h := headerCost js nd
    have added := growth js nd
    dsimp only [intervalSplitTapes,extra,cleanupWeight] at added
    dsimp only [nodeHeaderSetupRate] at h
    change _ + tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+_ at h
    omega
  suffices finishCall : ∀ code budget (keep : Fin T → Prop) last G m,
      Exec host code (mk z F) m (mk last G) → last.user = z.user → CleanupBound F G m budget →
      (∃ out, ParentStageWords (fun j => dst (j.castAdd 2)) dst c.cells out G ∧ packedChildOutput (c.w+1) c.cells (Fin.lastCases (fun _ => 0) (fun row j => y (finProdFinEquiv (j,row)))) out) →
      (∀ j, keep j → G.L j = S.L j ∧ G.R j = S.R j) → execute code budget keep by
    refine ⟨?_,?_⟩
    · intro keep subset branch
      obtain ⟨last,G,m,call,same,bill,out,frame⟩ := branch _ z F unchangedFrame preparedStock
        (splitControlBound bank F unused space) rows allHeaders clockAt cutWord emptyAt
      apply finishCall _ _ _ last G m call same bill out
      intro j hj
      have before := unchangedFrame j (subset j hj)
      exact ⟨(frame j hj).1.trans before.1,(frame j hj).2.trans before.2⟩
    · refine (fun h (f : _ → _) => And.intro h (f h)) ?_ ?_
      · intro k ports slots cleared entry installed owned outputOff headersAway vacant worker
        have distinctSlots : slots.Nodup := by
          simpa [slots,frameSlots] using (List.nodup_finRange _).map ports.injective
        have inputOff k : fan k ∉ slots := fun mem => (outside _ (owned _ mem)).1 _ rfl
        have cmpOff k : cmp k ∉ slots := fun mem => (outside _ (owned _ mem)).2.2 _ rfl
        have bankOffFrame j : bank j ∉ slots := fun mem => (outside _ (owned _ mem)).1 j rfl
        obtain ⟨last,G,m,call,same,bill,out,restored⟩ := worker.suspend distinctSlots installed inputOff outputOff
          headersAway cmpOff _ z F (by
            constructor
            · intro j hj
              by_cases mem : j ∈ slots
              · simp [clearSlots,replaceBank,mem]
              · simpa [clearSlots,replaceBank,mem] using
                  And.intro ((unchangedFrame j hj).1.trans (vacant j hj mem).1)
                    ((unchangedFrame j hj).2.trans (vacant j hj mem).2)
            · apply splitControlBound bank
              · intro j off
                simpa [clearSlots,replaceBank,bankOffFrame] using unused j off
              · intro j
                simpa [clearSlots,replaceBank,bankOffFrame] using space j) rows allHeaders clockAt cutWord emptyAt
        have sizes := List.map_congr_left (l := slots)
          (f := fun j => (F.L j).length+(F.R j).length+2)
          (g := fun j => (S.L j).length+(S.R j).length+2) (fun j hj => by
            rw [(unchangedFrame j (owned j hj)).1,(unchangedFrame j (owned j hj)).2])
        rw [sizes] at bill
        exact finishCall _ _ _ last G m call same bill out (fun j hj =>
          ⟨(restored j hj).1.trans (unchangedFrame j (owned j hj)).1,
           (restored j hj).2.trans (unchangedFrame j (owned j hj)).2⟩)
      · intro suspend V H parentFan ret apart place data parentWords controlStock slots cleared label procedures owned outputOff headersAway vacant worker
        have installed : SuspendedBank host cleared slots (frameEntry label cleared _ le_rfl) := by
          simpa only [slots,frameSlots,List.map_reverse,List.map_map,Function.comp_def] using
            frameProcedure_installed (moveFramePorts parentFan ret apart place) label cleared host procedures _ le_rfl
        obtain ⟨last,G,n,call,same,bill,out,size,restored⟩ := suspend
          (moveFramePorts parentFan ret apart place) _ installed owned outputOff headersAway vacant worker
        let frameSize := fun j => (S.L j).length+(S.R j).length+2
        have count : slots.length = 3+(142081+2) := by simp [slots,frameSlots]
        have total := parentMoveFrameCost parentFan ret apart place S data parentWords
        change (slots.map frameSize).sum = _ at total
        change CleanupBound S G n (price+4*slots.length+1+(prime+8)*(slots.map frameSize).sum+2000000000*p.cells+3*bound) at bill
        rw [count,total] at bill
        have controlBound : (∑ j, frameSize (place (ret j))) +
            (∑ j : Fin 2, frameSize (place (parentFan (j.natAdd 142081)))) ≤ tapeCharge cleanupWeight (moveControlPorts (parentFan.trans place) (ret.trans place)) S := by
          have small j : frameSize j ≤ cleanupWeight (S.L j) (S.R j) := by dsimp [frameSize,cleanupWeight]; omega
          simp only [moveControlPorts,tapeCharge,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
          exact Nat.add_le_add (Finset.sum_le_sum (fun j _ => small _)) (Finset.sum_le_sum (fun j _ => small _))
        refine ⟨last,G,n,call,same,?_,out,size,restored⟩
        intro js nd
        apply (bill js nd).trans
        repeat apply Nat.add_le_add_left
        repeat apply Nat.add_le_add_right
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_left
        rw [Nat.add_left_comm]
        exact Nat.add_le_add_left (controlBound.trans controlStock) _
  intro code budget keepTape last G m call same callCost out restored
  obtain ⟨y,returned,action⟩ := out
  have rowsOut := ParentStageWords.returnFan (bank := Function.Embedding.refl (Fin T)) returned
  obtain ⟨w,H,t,ret,finalUser,payloadOut,outputSize,mergeFrame,cost⟩ := finish pos (fun row => y row.castSucc) last G
    ((returnedMergeBank_owners saved (childReturnFan dst) disjoint) ▸ rowsOut)
  rw [show ports 0 = saved 0 from returnedMergeBank_target ..] at payloadOut outputSize
  rw [size] at outputSize
  let W := CopyChildLayout.spectators c.node / 142080
  have transposeOut := mergedTranspose _ _ _ W c.packedCells size x y action payloadOut
  have layout := scheduledPackedDescriptor c.node (c.w+1) c.width (c.rows ▸ dvd_mul_right ..)
  have canonical : RecordPayload (saved 0) (fun _ => blank) 0
      (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) H := by
    let output (v : Descriptor) := ∀ h : volume prime v = p.cells,
      RecordPayload (saved 0) (fun _ => blank) 0
        (Shared50RecursiveNodeRows.transpose (one_dvd v.rows) (fun j => x (j.cast h))) H
    have aligned : output (packedDescriptor (64*(c.w+1)) (W*142080)) := fun _ => transposeOut
    exact ((congrArg output layout).mpr aligned) mass
  have lift {code s f n} (run : Exec empty code s n f) :=
    stateMap_exec id id (fun _ => rfl) Empty.elim (body' := host) (fun e => nomatch e) run
  refine ⟨w,H,_,(((lift ((prep.seq copy).seq exec)).seq call).seq (lift ret)),
    finalUser.trans (same.trans (zu.trans (wu.trans user))),?_,canonical,outputSize,fun j hj off =>
      ⟨(mergeFrame j off).1.trans (restored j hj).1,(mergeFrame j off).2.trans (restored j hj).2⟩⟩
  apply coverReturnCharge saved stock
  intro js nd covered
  have mergeCost := cost js nd (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · rw [show ports 0 = saved 0 from returnedMergeBank_target ..]
      exact covered 0
    · rw [show ports (mergeInnerPort 0) = saved 1 from returnedMergeBank_inner saved _ disjoint 0]
      exact covered 1
    · rw [show ports (mergeInnerPort 1) = saved 2 from returnedMergeBank_inner saved _ disjoint 1]
      exact covered 2)
  have childCost := callCost js nd
  have charge := headerCost js nd
  have added := growth js nd
  dsimp only [intervalSplitTapes,extra,cleanupWeight] at added
  change _ + tapeCharge cleanupWeight js H ≤ tapeCharge cleanupWeight js S+_
  change t+tapeCharge cleanupWeight js H ≤ tapeCharge cleanupWeight js G+_ at mergeCost
  change m+tapeCharge cleanupWeight js G ≤ tapeCharge cleanupWeight js F+_ at childCost
  change a+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+_ at charge
  rw [size] at mergeCost
  norm_num [intervalSplitTapes] at mergeCost
  dsimp only [nodeHeaderSetupRate] at charge
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
