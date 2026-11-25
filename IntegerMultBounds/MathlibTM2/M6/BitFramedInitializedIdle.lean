module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedIdlePack
public import IntegerMultBounds.MathlibTM2.M6.BitInitializedIdlePack

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedInitializedIdleNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Initialize the owner record and clear its private tapes after an idle call. -/
theorem framedInitializedIdlePack {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (stage : Fin 9) (j : Fin idleCopies.length)
    {Z : ℕ} (arena : Fin ((rowSwapBlock.tapes+35)+T) ↪ Fin Z) (chart : Fin 6 ↪ Fin Z)
    (chartOff : ∀ i j, arena i ≠ chart j) :
    let k := idleCopies[j.val].2
    let index := idleDirectoryIndex (stage,j)
    let e := idleInterval stage k
    let B := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (base rowSource)
    let table := fun f => embProg share id (host f)
    let outer := fun f => embProg arena id (table f)
    let physical := ports.trans arena
    ∃ (code : Pr P Z Q prime U) (setup swaps rate : ℕ),
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let valid := fun S : Stacks T prime =>
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) ∧
      ∀ j, j ∉ Set.range (rowSmall.trans base) → S.L j = [] ∧ S.R j = []
    let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
      let W := p.idleWidth*142080
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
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
  intro k index e B recordPorts owner share table outer physical
  classical
  let work := ((List.finRange B).erase owner).map physical
  have unique : work.Nodup := ((List.nodup_finRange B).erase owner).map physical.injective
  have member j : j ∈ work ↔ ∃ l, l ≠ owner ∧ physical l = j := by
    simp [work,List.Nodup.mem_erase_iff (List.nodup_finRange B)]
  let hdr := fun i : Fin 3 => chart (i.castAdd 3)
  have regs (i : Fin 3) (l : Fin B) : [hdr i,physical l,chart 4,chart 5].Nodup := by
    have h4 : i.castAdd 3 ≠ 4 := by fin_cases i <;> decide
    have h5 : i.castAdd 3 ≠ 5 := by fin_cases i <;> decide
    simp [hdr,physical,chartOff,(chartOff _ _).symm,chart.injective.ne h4,chart.injective.ne h5,
      chart.injective.ne (by decide : (4 : Fin 6) ≠ 5)]
  obtain ⟨init,load⟩ := prepareIdleWorker outer arena (base rowSource) hdr (chart 3) (chart 4) (chart 5)
    (fun _ => (chartOff _ _).symm) (fun _ _ => chartOff _ _) (fun i => regs i _)
  obtain ⟨code,setup,swaps,rate,run⟩ := framedIdlePack host base out apart ports baseOff outOff entry framed chain capacity swapRoom stage j
  refine ⟨.seq (.seq init (embProg arena id code)) (clearWorkTapes work),setup,swaps,rate,?_⟩
  intro p blocks pos rows label wide D R smaller valid price W M inst x u S live words empty ha hs controls
  obtain ⟨v,A,n,start,vu,paid,stored,clear,frame,ext⟩ :=
    load p.w W u S x live (words 0) (words 1) (words 2) (words 3) empty ha hs
  have restore {X Y : Stacks Z prime} (controls : valid (embStk share (embStk arena X)))
      (frame : ∀ h, Y.L (arena (share h)) = X.L (arena (share h)) ∧ Y.R (arena (share h)) = X.R (arena (share h))) :
      valid (embStk share (embStk arena Y)) := by
    exact ⟨controls.1.restore (fun i _ => frame (base i)),fun i off =>
      ⟨(frame i).1.trans (controls.2 i off).1,(frame i).2.trans (controls.2 i off).2⟩⟩
  obtain ⟨z,G,m,y,exec,user,bill,out,free,ctrl,read⟩ :=
    run p blocks pos rows label wide D R smaller [] (fun _ => blank) 0 x (embDn arena v) (embStk arena A)
      ⟨stored.modulus,stored.width,stored.one,stored.padded,stored.clock,stored.archive,stored.scratch,stored.src,stored.dst⟩ clear (restore controls frame)
  obtain ⟨z',F,placed,_,same,view,outside⟩ :=
    exec_emb (ι := id) (body' := outer) arena.injective (fun _ => rfl) exec v rfl A rfl
  have ownerFrame := frame (base rowSource)
  change A.L (arena (share (base rowSource))) = _ ∧ A.R (arena (share (base rowSource))) = _ at ownerFrame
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
  have workerFrame := idleRecordWorkerFrame arena (base rowSource) F E (fun j off => kept j (by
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
      exact hj ⟨recordPorts l,eq⟩)
    exact ⟨k.1.trans (h.1.trans (ext j hj).1),k.2.trans (h.2.trans (ext j hj).2)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
