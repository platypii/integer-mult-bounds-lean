module

public import IntegerMultBounds.MathlibTM2.M6.BitInitializedIdlePack
public import IntegerMultBounds.MathlibTM2.M6.BitIdleControlSeed
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance liveIdlePackNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Run one idle interval from live parent controls, restoring every tape except the owner. -/
theorem liveIdlePack {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (stage : Fin 9) (k : Fin 222) (index : Fin nodeChildren5.length)
    (installed : IdlePackOn blocks registers directory counters split source temp buffer D R dst host stage k index)
    {Z : ℕ} (arena : Fin (B+((T+N)+10)) ↪ Fin Z) (chart : Fin 6 ↪ Fin Z)
    (apart : ∀ i j, arena i ≠ chart j) (parent : Fin (T+N) ↪ Fin Z)
    (outside : ∀ i j, arena i ≠ parent j) (parentChart : ∀ i j, parent i ≠ chart j) :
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
    let H := (T+N)+10
    let worker := fun j => embProg place id (host j)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let table := fun j => embProg share id (worker j)
    let outer := fun j => embProg arena id (table j)
    let physical := ports.trans arena
    let reset := parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
      (registers 38) counters temp buffer
    reset.Nodup → source ∉ reset → (∀ j k, bank j ≠ regs k) → (∀ j, payload ≠ bank j) →
    ∃ (code : Pr Label Z Q prime U) (setup swaps rate : ℕ),
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      64*p.cutoff < 49*(p.w+1) →
      (4096*p.cutoff < 49*(nodeChildren5[index.val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p index) →
      let W := p.idleWidth*142080
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let price := cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2
      ∀ (x : Fin (M^128*W) → ZMod 2) u S,
        RecordPayload (physical owner) (fun _ => blank) 0 x S →
        (∀ i : Fin 4, S.R (chart (i.castAdd 2)) = stageChartWords (p.w+1) W false i) →
        (∀ j, j ≠ ports owner → S.L (arena j) = [] ∧ S.R (arena j) = []) →
        S.R (chart 4) = [] → S.R (chart 5) = [] → MoveControls p r fields cut count tmp buf (embStk parent S) →
        ∃ z F n y, Exec outer code (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n (300*p.cells+((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
            (price+4*cleanupWeight (S.L (physical owner)) (S.R (physical owner))+
              rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells))+4*(B-1)+1)+4*(B+H)+1+14*p.cells+19) ∧
          RecordPayload (physical owner) (fun _ => blank) 0 y F ∧
          cleanupWeight (F.L (physical owner)) (F.R (physical owner)) = 2*p.cells+4 ∧
          parentIntervalRead stage k (p.w+1) W x y ∧
          ∀ j, j ≠ physical owner → F.L j = S.L j ∧ F.R j = S.R j := by
  intro caller regs fields count bank payload tmp buf r cut place Label H worker ports owner share table outer physical
    reset unique sourceOff bankOff payloadBank
  let header := parentMoveHeaders r fields cut
  have resetMap : reset.map caller = parentMoveReset r fields cut count tmp buf := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have distinct := resetMap ▸ unique.map caller.injective
  have away j (hj : j ∈ parentMoveReset r fields cut count tmp buf) : j ≠ payload := by
    rintro rfl
    rw [← resetMap] at hj
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp hj
    exact sourceOff (caller.injective eq ▸ hl)
  have suffixHeader (j : Fin N) i : j.natAdd T ≠ header i := by
    have h : header i ∈ reset.map caller := resetMap ▸ List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨l,_,eq⟩ := List.mem_map.mp h
    rw [← eq]
    intro same
    have v := congrArg Fin.val same
    change T+j.val = l.val at v
    omega
  let base := (place.trans share).trans arena
  obtain ⟨copy,seed⟩ := installIdleControls outer parent base r fields cut count tmp buf (chart 4) (chart 5)
    distinct (fun _ _ => outside _ _) (fun i => by
      simp [base,(outside _ _).symm,parentChart,apart,chart.injective.ne (by decide : (4 : Fin 6) ≠ 5)])
  obtain ⟨code,setup,swaps,rate,run⟩ := initializedIdlePack blocks registers directory counters split source temp buffer
    D R dst host stage k index installed arena chart apart
  let fan : Fin 1 ↪ Fin (B+H) := ⟨fun _ => ports owner,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨release,finish⟩ := releaseWindowBank outer arena fan
  let bankPort := scheduledRecordPorts physical
  let compact : Pr Label Z Q prime U := compactOwner (physical owner) (bankPort 0) (bankPort 1)
  refine ⟨.seq (.seq (.seq copy code) release) compact,setup,swaps,rate,?_⟩
  intro localRate leafRate localRoom leafRoom p pos rows label splitOff wide recurse W M inst price x u S live words empty ht hs controls
  have splitHeader j i : bank j ≠ header i := by
    fin_cases i
    · exact bankOff j 0
    · exact bankOff j 1
    · exact bankOff j 2
    · exact bankOff j 38
    · exact splitOff j 1
    · exact splitOff j 2
    · exact splitOff j 3
    · exact splitOff j 6
  have mem i : header i ∈ parentMoveReset r fields cut count tmp buf := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have shared : share (place payload) = ports owner := Record.payloadBank_shared _ _
  have priv j (ne : j ≠ payload) : share (place j) ≠ ports owner :=
    fun eq => ne (place.injective (share.injective (eq.trans shared.symm)))
  obtain ⟨v,A,n,start,user,paid,ctrl,left,frame⟩ := seed p u S controls
    (fun j hj => empty _ (priv j (away j hj))) ht hs
  have same j (off : ∀ i, base (header i) ≠ j) : A.L j = S.L j ∧ A.R j = S.R j :=
    ⟨congrFun left j,frame j off⟩
  have record l i : base (header i) ≠ physical l := by
    intro eq
    have h := arena.injective eq
    change share (place (header i)) = l.castAdd H at h
    rw [show share (place (header i)) = (place (header i)).natAdd B from
      Record.payloadBank_private _ _ _ (place.injective.ne (away _ (mem i)))] at h
    have v := congrArg Fin.val h
    simp only [Fin.val_natAdd,Fin.val_castAdd] at v
    omega
  have kept := same _ (record owner)
  have ownerLive : RecordPayload (physical owner) (fun _ => blank) 0 x A := by
    intro j
    rw [kept.1,kept.2]
    exact live j
  have vacant h (ne : share h ≠ ports owner) (off : ∀ i, place (header i) ≠ h) :
      A.L (arena (share h)) = [] ∧ A.R (arena (share h)) = [] := by
    have k := same _ (fun i eq => off i (share.injective (arena.injective eq)))
    exact ⟨k.1.trans (empty _ ne).1,k.2.trans (empty _ ne).2⟩
  have extra (j : Fin N) : j.natAdd T ≠ payload := by
    intro eq
    have h := congrArg Fin.val eq
    change T+j.val = source.val at h
    omega
  have tail (j : Fin 10) (l : Fin (T+N)) : place l ≠ j.natAdd (T+N) := by
    intro eq
    have h := congrArg Fin.val eq
    change l.val = T+N+j.val at h
    omega
  have chartFrame j := same (chart j) (fun _ => apart _ _)
  obtain ⟨z,D,m,y,exec,zu,bill,out,_,_,read,ext⟩ := run localRate leafRate localRoom leafRoom p pos rows label splitOff wide recurse x v A ownerLive
    (fun i => (chartFrame _).2.trans (words i)) (fun j ne => by
      have k := same _ (record j)
      have blank := empty _ (ports.injective.ne (fun eq => ne (congrArg Fin.val eq)))
      exact ⟨k.1.trans blank.1,k.2.trans blank.2⟩)
    ((chartFrame _).2.trans ht) ((chartFrame _).2.trans hs)
    ⟨ctrl,fun j => vacant _ (priv _ (payloadBank j).symm) (fun i => place.injective.ne (splitHeader j i).symm),
      fun j => vacant _ (priv _ (extra j)) (fun i => place.injective.ne (suffixHeader j i).symm),
      fun j => vacant _ (fun eq => tail j payload (share.injective (eq.trans shared.symm)).symm) (fun i => tail j (header i))⟩
  rw [kept.1,kept.2] at bill
  obtain ⟨last,F,t,done,lastUser,total,ownerKept,rest⟩ := finish z S D _ _ (paid.seq bill)
    (fun i off => empty i (off 0).symm) (fun l off => by
      have k := ext l (fun ⟨i,eq⟩ => off i eq)
      have h := same l (fun _ => off _)
      exact ⟨k.1.trans h.1,k.2.trans h.2⟩)
  have word : WordAtZero y (F.L (physical owner)) (F.R (physical owner)) := by
    have h := ownerKept 0
    change F.L (physical owner) = D.L (physical owner) ∧ F.R (physical owner) = D.R (physical owner) at h
    intro j
    rw [h.1,h.2,← encodedOwnerCell]
    simpa only [sub_zero] using out j
  have clear (i : Fin 35) (ne : i ≠ 24) : F.L (bankPort i) = [] ∧ F.R (bankPort i) = [] := by
    have off : bankPort i ≠ physical owner := bankPort.injective.ne ne
    have h := rest _ (fun _ => off.symm)
    have e := empty _ (fun eq => off (congrArg arena eq))
    exact ⟨h.1.trans e.1,h.2.trans e.2⟩
  have separate : [physical owner,bankPort 0,bankPort 1].Nodup := by
    change [bankPort 24,bankPort 0,bankPort 1].Nodup
    exact (show ([24,0,1] : List (Fin 35)).Nodup by decide).map bankPort.injective
  obtain ⟨v',user',compactRun⟩ := compactOwner_exec outer _ _ _ separate y last F word
    (clear 0 (by decide)).1 (clear 0 (by decide)).2 (clear 1 (by decide)).2
  let xs := List.ofFn fun i => SparseRoleCircuit.encode (a := prime) (y i)
  let G := {F with L := Function.update F.L (physical owner) [], R := Function.update F.R (physical owner) xs}
  have hl : G.L (physical owner) = [] := Function.update_self ..
  have hr : G.R (physical owner) = xs := Function.update_self ..
  refine ⟨v',G,_,y,((start.seq exec).seq done).seq compactRun,user'.trans (lastUser.trans (zu.trans user)),?_,?_,?_,read,?_⟩
  · have cost := compactCharge (physical owner) S F xs total
    simp only [xs,List.length_ofFn] at cost
    convert cost using 1
    dsimp only [M,W,price,H,CutoffNodeInput.cells]
    omega
  · intro j
    rw [hl,hr,sub_zero,encodedOwnerCell,readAt_nil_left,putWord_blank_zero]
  · simp [hl,hr,xs,cleanupWeight,CutoffNodeInput.cells]
  · intro j ne
    simpa only [G,Function.update_of_ne ne] using rest j (fun _ => ne.symm)

end IntegerMultBounds.MathlibTM2.M6.BitNode
