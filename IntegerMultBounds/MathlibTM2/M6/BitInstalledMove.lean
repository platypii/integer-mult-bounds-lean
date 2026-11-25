module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledMoveSplit
public import IntegerMultBounds.MathlibTM2.M6.BitHeaderBandBranch

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Every scheduled child receives the physical counter and return-tape bound
established by the splitter. -/
abbrev ScheduledMoveRun {P U : Type} {T N Q : ℕ} (host : Option P → Pr (Option P) (T+N) Q prime U)
    (code : Pr (Option P) (T+N) Q prime U) (split : Fin (intervalSplitTapes+1) ↪ Fin T) (caller : Fin T ↪ Fin (T+N))
    (dst : Fin (142081+2) ↪ Fin (T+N)) (headers : Fin 12 → Fin (T+N)) (cmp : Fin 10 ↪ Fin (T+N))
    (c : CutoffNodeInput) (price : ℕ) :=
  let fan := ((withHelperPort (intervalOwners 142080)).trans split).trans caller
  HeaderRowRunFrom host code fan dst headers cmp
    (fun S => (∀ j ∈ Set.range (Fin.natAddEmb T (m := N)), S.L j = [] ∧ S.R j = []) ∧
      MoveControlBound fan ((moveReturnPorts.trans split).trans caller) c.cells S) c price

abbrev ScheduledMoveEntry {P U : Type} {T N Q : ℕ} (host : Option P → Pr (Option P) (T+N) Q prime U) :=
  @ScheduledMoveRun P U T N Q host (.call none)

/-- Test the child's band in the parent's units, using the actual scheduled rank. -/
theorem scheduledChildBand_iff (p c : CutoffNodeInput) (i : Fin nodeChildren5.length)
    (child : c.node = scheduledChild prime p.node i) (cut : c.cutoff = p.cutoff) :
    49*(c.w+1) ≤ 64*c.cutoff ↔ 49*(nodeChildren5[i.val]*(p.w+1)) ≤ 4096*p.cutoff := by
  have width := c.width
  change c.node.width = _ at width
  rw [child] at width
  change nodeChildren5[i.val]*(p.node.width/64) = 64*(c.w+1) at width
  rw [p.width,Nat.mul_div_cancel_left _ (by decide)] at width
  rw [width,cut]
  omega

/-- One parent-width bound suffices for every scheduled rank. -/
theorem scheduledChildBand (p c : CutoffNodeInput) (i : Fin nodeChildren5.length)
    (child : c.node = scheduledChild prime p.node i) (cut : c.cutoff = p.cutoff)
    (width : 49*(42*(p.w+1)) ≤ 4096*p.cutoff) : 49*(c.w+1) ≤ 64*c.cutoff :=
  (scheduledChildBand_iff p c i child cut).2 ((Nat.mul_le_mul_left 49
    (Nat.mul_le_mul_right _ (nodeChildren5_le i))).trans width)

/-- Execute a scheduled MOVE through the common dispatcher using the first-band proof or the recursive
row-call hypothesis for a wider child. Clear the designated caller scratch tapes on return,
charging their initial stock even when the recursive call leaves them dirty. -/
theorem installedBandMove {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (scratchPorts : List (Fin T)) (unique : scratchPorts.Nodup) (sourceOff : source ∉ scratchPorts) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (minLocal minLeaf : ℝ),
    let caller := Fin.castAddEmb N (n := T)
    let reset := scratchPorts.map caller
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
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (code : Fin nodeChildren5.length → Prog)
      (band : Prog) (procedures : P → Prog), ∀ (host : Label → Prog) (wide : Prog),
    host none = recursiveBandDispatch (moveComparePorts.trans regs) wide band →
    (∀ f, host (some (.inl f)) = procedures f) →
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R →
    RecursiveRowClosure
      (ScheduledMoveEntry host split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs))
      (ScheduledMoveRun host wide split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs)) blocks D R ∧
    ∀ (i : Fin nodeChildren5.length) (p c : CutoffNodeInput)
      (child : c.node = scheduledChild prime p.node i),
      p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) → c.root = p.root → c.depth = p.depth →
      c.path = p.path++[i] → c.cutoff = p.cutoff → c.cutoff < c.node.width →
      (4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) →
        ScheduledMoveEntry host split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs)
          c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks (T+N) prime),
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
      (∀ j : Fin N, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ z F n, Exec host (code i) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)+2000000000*p.cells+3*cleanupWeight (S.L payload) (S.R payload)+4*(N+intervalSplitTapes+1)+2+tapeCharge cleanupWeight reset S) ∧
        RecordPayload payload (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        cleanupWeight (F.L payload) (F.R payload) ≤ 1192*p.cells+4 ∧
        (∀ j, F.L (bank j) = [] ∧ F.R (bank j) = []) ∧
        (∀ j : Fin N, F.L (j.natAdd T) = [] ∧ F.R (j.natAdd T) = []) ∧
        ∀ j ∈ reset, F.L j = [] ∧ F.R j = [] := by
  obtain ⟨q,build⟩ := installedHeaderRowDispatch (U := U) (K := K) (T := T) blocks
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build room
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro caller reset regs fields count bank payload tmp buf r cut Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity
  let fan := (withHelperPort (intervalOwners 142080)).trans split
  let localRegs := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers
  let headers := moveSeedHeaders localRegs directory (registers 38)
  let cmp := moveComparePorts.trans regs
  obtain ⟨dst,away,band,procedures,table⟩ := install fan headers cmp
  let saved : Fin 3 ↪ Fin (T+N) := ⟨![payload,bank (moveReturnPorts 1),bank (moveReturnPorts 2)],by
    intro a b eq
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (payloadBank _ eq) |
      exact False.elim (payloadBank _ eq.symm) |
      exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (moveReturnPorts.injective (bank.injective eq))) |
      exact False.elim ((by decide : (2 : Fin 3) ≠ 1) (moveReturnPorts.injective (bank.injective eq)))⟩
  have disjoint j k : saved j ≠ childReturnFan dst k := by
    have aux (l : Fin 3) : bank (moveReturnPorts l) ≠ childReturnFan dst k :=
      (away _ (fun a => split.injective.ne (moveReturnPorts_disjoint l a).symm) _).symm
    fin_cases j
    · apply Ne.symm
      apply away source _ _
      intro a eq
      exact payloadBank _ (congrArg caller eq.symm)
    · exact aux 1
    · exact aux 2
  have prepare (i : Fin nodeChildren5.length) := scheduledMoveSplit (U := U) regs fields count bank payload tmp buf dst saved disjoint i
    fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadCount payloadOff apart copyPorts capacity
  choose prep merge execute using prepare
  let embed := fun code : Pr Empty (T+N) Q prime U => stateMapProg id id (Empty.elim : Empty → Label) code
  let suffix := (List.finRange N).map (Fin.natAddEmb T)
  let scratch := List.finRange (intervalSplitTapes+1)
  let work := suffix ++ scratch.map bank
  let release : Prog := clearWorkTapes work
  refine ⟨dst,fun i => ((((embed (prep i)).seq (.call none)).seq (embed (merge i))).seq release).seq (clearWorkTapes reset),band,procedures,?_⟩
  intro host wide dispatch installed
  let ready := fun (c : CutoffNodeInput) (S : Stacks (T+N) prime) =>
    (∀ j ∈ Set.range (Fin.natAddEmb T (m := N)), S.L j = [] ∧ S.R j = []) ∧
    MoveControlBound (fan.trans caller) ((moveReturnPorts.trans split).trans caller) c.cells S
  have run D R hd hr := table host wide dispatch installed D R hd hr ready (fun _ _ h => h.1)
  have ports : moveSeedHeaders r fields cut = fun j => caller (headers j) := by
    funext j
    fin_cases j <;> rfl
  intro D R localRoom leafRoom
  refine ⟨?_,?_⟩
  · rw [ports]
    exact (run D R localRoom leafRoom).2
  intro i p c child positive rows label root depth path cutEq active width x u S data left free tl tr br empty clock radix middle fresh inherited cutoff off record mass vacant
  let privateTape := Set.range (Fin.natAddEmb T (m := N))
  have separate (j : Fin T) (k : Fin N) : caller j ≠ k.natAdd T := by
    intro eq
    have h := congrArg Fin.val eq
    change j.val = T+k.val at h
    omega


  have h : ScheduledMoveEntry host split caller dst (moveSeedHeaders r fields cut) cmp
      c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node) := by
    by_cases fits : 49*(nodeChildren5[i.val]*(p.w+1)) ≤ 4096*p.cutoff
    · rw [ports]
      exact (run D R localRoom leafRoom).1 c ⟨root ▸ positive,by simpa only [depth,root] using rows,root ▸ label,active⟩ ((scheduledChildBand_iff p c i child cutEq).2 fits)
    · exact width (Nat.lt_of_not_ge fits)
  obtain ⟨v,E,n,exec,user,bill,out,outputSize,_⟩ := (execute i host (.call none) p c child x u S data left free tl tr br empty clock radix middle fresh inherited cutoff off privateTape
    (by rintro _ ⟨k,rfl⟩; exact ⟨fun j => separate _ _,(separate _ _).symm,fun j => (separate _ _).symm⟩)
    (cleanupWeight (S.L payload) (S.R payload)) (by
      intro j
      have small (k) : cleanupWeight (S.L (bank k)) (S.R (bank k)) ≤ cleanupWeight (S.L payload) (S.R payload) := by
        simp [cleanupWeight,left,free]
      fin_cases j <;> first | exact le_rfl | exact small _) (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)).1 (fun _ => False)
    (fun _ hj => hj.elim) (by
      intro data v F frame _ controls rows words clockAt cutAt clear
      have ready := And.intro (b := MoveControlBound _ _ _ F) (a := ∀ j, privateTape j →
        F.L j = [] ∧ F.R j = []) (by
          rintro _ ⟨k,rfl⟩
          have kept := frame _ ⟨k,rfl⟩
          exact ⟨kept.1.trans (vacant k).1,kept.2.trans (vacant k).2⟩) controls
      obtain ⟨z,G,n,call,user,cost,out⟩ := h data v F ready rows words clockAt cutAt clear
      exact ⟨z,G,n,call,user,cost,out,fun _ hj => hj.elim⟩)
  have nd : work.Nodup := List.nodup_append.mpr ⟨(List.nodup_finRange _).map (Fin.natAddEmb T).injective,
    (List.nodup_finRange _).map bank.injective,by
      intro a ha b hb eq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
      exact separate _ _ eq.symm⟩
  obtain ⟨z,same,erase⟩ := clearWorkTapes_exec host work nd v E
  let F := {E with L := fun j => if j ∈ work then [] else E.L j, R := fun j => if j ∈ work then [] else E.R j}
  have clean j (hj : j ∈ work) : F.L j = [] ∧ F.R j = [] := by simp [F,hj]
  have total := cleanupBound_clearBank work nd bill (Nat.le_refl (tapeCharge cleanupWeight work E+1))
    (F := F) clean (fun j => by by_cases h : j ∈ work <;> simp [F,h])
  have stock : tapeCharge cleanupWeight work S ≤ 4*(N+intervalSplitTapes+1) := by
    have eq := List.map_congr_left (l := work) (f := fun j => cleanupWeight (S.L j) (S.R j)) (g := fun _ => 4)
      (by
        intro j hj
        rcases List.mem_append.mp hj with hs | hb
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
          simp [cleanupWeight,(vacant k).1,(vacant k).2]
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
          simp [cleanupWeight,left,free])
    unfold tapeCharge
    rw [eq,List.map_const',List.sum_replicate_nat]
    simp only [work,scratch,suffix,List.length_append,List.length_map,List.length_finRange]
    omega
  simp only [cutEq,depth,path,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,child] at total
  have kept : payload ∉ work := by
    intro mem
    rcases List.mem_append.mp mem with hs | hb
    · obtain ⟨k,_,eq⟩ := List.mem_map.mp hs
      exact separate _ _ eq.symm
    · obtain ⟨k,hk,eq⟩ := List.mem_map.mp hb
      exact payloadBank _ eq.symm
  have resetDistinct : reset.Nodup := unique.map caller.injective
  have keepPayload : payload ∉ reset := by
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    exact sourceOff (caller.injective eq ▸ hj)
  obtain ⟨last,unchanged,release⟩ := clearWorkTapes_exec host reset resetDistinct z F
  let G := {F with L := fun j => if j ∈ reset then [] else F.L j,
                   R := fun j => if j ∈ reset then [] else F.R j}
  have released j (h : j ∈ reset) : G.L j = [] ∧ G.R j = [] := by simp [G,h]
  have prior j (h : j ∈ work) : G.L j = [] ∧ G.R j = [] := by
    by_cases mem : j ∈ reset
    · exact released j mem
    · simpa [G,mem] using clean j h
  have combined := cleanupBound_clearBank reset resetDistinct total
    (Nat.le_refl (tapeCharge cleanupWeight reset F+1)) (F := G) released
    (fun j => by by_cases h : j ∈ reset <;> simp [G,h])
  refine ⟨last,G,_,(exec.seq erase).seq release,unchanged.trans (same.trans user),?_,?_,?_,?_,?_,released⟩
  · intro js nds
    apply (combined js nds).trans
    apply Nat.add_le_add_left
    omega
  · intro j
    change RecordPayload payload (fun _ => blank) 0 _ E at out
    simpa only [G,F,ite_eq_right keepPayload,ite_eq_right kept] using out j
  · change (E.L payload).length + (E.R payload).length ≤ _ at outputSize
    simp only [G,F,ite_eq_right keepPayload,ite_eq_right kept,cleanupWeight]
    omega
  · intro j
    exact prior _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j)))
  · intro j
    exact prior _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))

end IntegerMultBounds.MathlibTM2.M6.BitNode
