module

public import IntegerMultBounds.MathlibTM2.M6.BitStageChartWords
public import IntegerMultBounds.MathlibTM2.M6.BitClearBank
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledIdlePack
public import IntegerMultBounds.MathlibTM2.M6.BitIdleRecordLoad

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance initializedIdlePackNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Initialize a live owner record and run the scheduled idle child on the shared dispatcher. -/
theorem initializedIdlePack {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (stage : Fin 9) (k : Fin 222) (index : Fin nodeChildren5.length)
    (installed : IdlePackOn blocks registers directory counters split source temp buffer D R dst host stage k index)
    {Z : ℕ} (arena : Fin (B+((T+N)+10)) ↪ Fin Z) (chart : Fin 6 ↪ Fin Z)
    (apart : ∀ i j, arena i ≠ chart j) :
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
    ∃ (code : Pr Label Z Q prime U) (setup swaps rate : ℕ),
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      64*p.cutoff < 49*(p.w+1) →
      (4096*p.cutoff < 49*(nodeChildren5[index.val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p index) →
      let valid := fun S : Stacks H prime =>
        MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
      let W := p.idleWidth*142080
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let price := cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2
      ∀ (x : Fin (M^128*W) → ZMod 2) u S,
        RecordPayload (physical owner) (fun _ => blank) 0 x S →
        (∀ i : Fin 4, S.R (chart (i.castAdd 2)) = stageChartWords (p.w+1) W false i) →
        (∀ j, j.val ≠ 24 → S.L (physical j) = [] ∧ S.R (physical j) = []) →
        S.R (chart 4) = [] → S.R (chart 5) = [] → valid (embStk share (embStk arena S)) →
        ∃ z F n y, Exec outer code (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n ((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
            (price+3*cleanupWeight (S.L (physical owner)) (S.R (physical owner))+
              rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells))+4*(B-1)+1) ∧
          RecordPayload (physical owner) (fun _ => blank) 0 y F ∧
          (∀ j, j.val ≠ 24 → F.L (physical j) = [] ∧ F.R (physical j) = []) ∧
          valid (embStk share (embStk arena F)) ∧ parentIntervalRead stage k (p.w+1) W x y ∧
          ∀ j, j ∉ Set.range arena → F.L j = S.L j ∧ F.R j = S.R j := by
  intro caller regs fields count bank payload tmp buf r cut place Label H worker ports owner share table
    outer physical
  classical
  let work := ((List.finRange B).erase owner).map physical
  have unique : work.Nodup := ((List.nodup_finRange B).erase owner).map physical.injective
  have member j : j ∈ work ↔ ∃ l, l ≠ owner ∧ physical l = j := by
    simp [work,List.Nodup.mem_erase_iff (List.nodup_finRange B)]
  let hdr := fun i : Fin 3 => chart (i.castAdd 3)
  have regs (i : Fin 3) (l : Fin B) : [hdr i,physical l,chart 4,chart 5].Nodup := by
    have h4 : i.castAdd 3 ≠ 4 := by fin_cases i <;> decide
    have h5 : i.castAdd 3 ≠ 5 := by fin_cases i <;> decide
    simp [hdr,physical,apart,(apart _ _).symm,chart.injective.ne h4,chart.injective.ne h5,
      chart.injective.ne (by decide : (4 : Fin 6) ≠ 5)]
  obtain ⟨init,load⟩ := prepareIdleWorker outer arena (place payload) hdr (chart 3) (chart 4) (chart 5)
    (fun _ => (apart _ _).symm) (fun _ _ => apart _ _) (fun i => regs i _)
  obtain ⟨code,setup,swaps,rate,run⟩ := installed
  refine ⟨.seq (.seq init (embProg arena id code)) (clearWorkTapes work),setup,swaps,rate,?_⟩
  intro localRate leafRate localRoom leafRoom p pos rows label splitOff wide recurse valid W M inst price x u S live words empty ha hs controls
  obtain ⟨v,A,n,start,vu,paid,stored,clear,frame,ext⟩ :=
    load p.w W u S x live (words 0) (words 1) (words 2) (words 3) empty ha hs
  have restore {X Y : Stacks Z prime} (controls : valid (embStk share (embStk arena X)))
      (frame : ∀ h, Y.L (arena (share h)) = X.L (arena (share h)) ∧ Y.R (arena (share h)) = X.R (arena (share h))) :
      valid (embStk share (embStk arena Y)) := by
    obtain ⟨ctrl,splitBlank,privateBlank,lastBlank⟩ := controls
    have vacant h (blank : X.L (arena (share h)) = [] ∧ X.R (arena (share h)) = []) :=
      And.intro ((frame h).1.trans blank.1) ((frame h).2.trans blank.2)
    exact ⟨ctrl.restore (fun j _ => frame (place j)),fun j => vacant _ (splitBlank j),
      fun j => vacant _ (privateBlank j),fun j => vacant _ (lastBlank j)⟩
  obtain ⟨z,G,m,y,exec,user,bill,out,free,ctrl,read⟩ :=
    run localRate leafRate localRoom leafRoom p pos rows label splitOff wide recurse [] (fun _ => blank) 0 x (embDn arena v) (embStk arena A)
      ⟨stored.modulus,stored.width,stored.one,stored.padded,stored.clock,stored.archive,stored.scratch,stored.src,stored.dst⟩ clear (restore controls frame)
  obtain ⟨z',F,placed,_,same,view,outside⟩ :=
    exec_emb (ι := id) (body' := outer) arena.injective (fun _ => rfl) exec v rfl A rfl
  have ownerFrame := frame (place payload)
  change A.L (arena (share (place payload))) = _ ∧ A.R (arena (share (place payload))) = _ at ownerFrame
  dsimp only [share] at ownerFrame
  rw [Record.payloadBank_shared] at ownerFrame
  change A.L (physical owner) = S.L (physical owner) ∧ A.R (physical owner) = S.R (physical owner) at ownerFrame
  have paidRun := paid.seq (CleanupBound.place arena outside (by rw [view]; exact bill))
  obtain ⟨last,lastUser,finish⟩ := clearWorkTapes_exec outer work unique z' F
  let E := {F with L := fun l => if l ∈ work then [] else F.L l, R := fun l => if l ∈ work then [] else F.R l}
  have cleared j (hit : j ∈ work) : E.L j = [] ∧ E.R j = [] := by simp [E,hit]
  have kept j (miss : j ∉ work) : E.L j = F.L j ∧ E.R j = F.R j := by simp [E,miss]
  have initial j (hit : j ∈ work) : S.L j = [] ∧ S.R j = [] := by
    obtain ⟨l,ne,rfl⟩ := (member j).mp hit
    exact empty l (fun eq => ne (Fin.ext eq))
  have stock : tapeCharge cleanupWeight work S = 4*(B-1) := by
    unfold tapeCharge
    rw [List.map_congr_left (g := fun _ => 4) (fun l h => by simp [cleanupWeight,(initial l h).1,(initial l h).2])]
    rw [List.map_const']
    simp [work,Nat.mul_comm,List.length_erase_of_mem (List.mem_finRange owner)]
  have total := cleanupBound_clearBank work unique paidRun (Nat.le_refl (tapeCharge cleanupWeight work F+1))
    (F := E) cleared (fun l => by by_cases hit : l ∈ work <;> simp [E,hit])
  rw [stock] at total
  have workerFrame := idleRecordWorkerFrame arena (place payload) F E (fun j off => kept j (by
    intro hit
    obtain ⟨l,ne,eq⟩ := (member j).mp hit
    exact off l (fun h => ne (Fin.ext h)) eq))
  have shared : E.L (physical owner) = F.L (physical owner) ∧ E.R (physical owner) = F.R (physical owner) :=
    kept _ (fun hit => by
      obtain ⟨l,ne,eq⟩ := (member _).mp hit
      exact ne (physical.injective eq))
  refine ⟨last,E,_,y,(start.seq placed).seq finish,lastUser.trans (same.trans (user.trans vu)),?_,?_,?_,?_,read,?_⟩
  · rw [← ownerFrame.1,← ownerFrame.2]
    exact total
  · intro j
    rw [shared.1,shared.2]
    have src := out.src j
    rw [← view] at src
    change readAt blank (F.L (physical owner)) (F.R (physical owner)) (j-0) = _ at src
    simpa only [List.map_ofFn] using src
  · intro l ne
    exact cleared _ ((member _).mpr ⟨l,fun eq => ne (congrArg Fin.val eq),rfl⟩)
  · rw [← view] at ctrl
    exact restore ctrl workerFrame
  · intro j hj
    have h := outside j (fun i eq => hj ⟨i,eq⟩)
    have k := kept j (fun hit => by
      obtain ⟨l,_,eq⟩ := (member j).mp hit
      exact hj ⟨ports l,eq⟩)
    exact ⟨k.1.trans (h.1.trans (ext j hj).1),k.2.trans (h.2.trans (ext j hj).2)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
