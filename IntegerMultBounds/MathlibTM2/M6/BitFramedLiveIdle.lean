module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedInitializedIdle
public import IntegerMultBounds.MathlibTM2.M6.BitLiveIdlePack

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedLiveIdleNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Execute an idle call from live parent controls and restore all tapes except the owner. -/
theorem framedLiveIdlePack {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (stage : Fin 9) (j : Fin idleCopies.length)
    {Z : ℕ} (arena : Fin ((rowSwapBlock.tapes+35)+T) ↪ Fin Z) (chart : Fin 6 ↪ Fin Z)
    (chartOff : ∀ i j, arena i ≠ chart j) (parent : Fin rowT ↪ Fin Z)
    (outside : ∀ i j, arena i ≠ parent j) (parentChart : ∀ i j, parent i ≠ chart j) :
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
    let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
      let W := p.idleWidth*142080
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      ∀ (x : Fin (M^128*W) → ZMod 2) u S,
        RecordPayload (physical owner) (fun _ => blank) 0 x S →
        (∀ i : Fin 4, S.R (chart (i.castAdd 2)) = stageChartWords (p.w+1) W false i) →
        (∀ j, j ≠ ports owner → S.L (arena j) = [] ∧ S.R (arena j) = []) →
        S.R (chart 4) = [] → S.R (chart 5) = [] → MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk parent S) →
        ∃ z F n y, Exec outer code (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n (300*p.cells+((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
            (price+4*cleanupWeight (S.L (physical owner)) (S.R (physical owner))+
              rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells))+4*(B-1)+1)+4*(B+T)+1+14*p.cells+19) ∧
          RecordPayload (physical owner) (fun _ => blank) 0 y F ∧
          cleanupWeight (F.L (physical owner)) (F.R (physical owner)) = 2*p.cells+4 ∧
          parentIntervalRead stage k (p.w+1) W x y ∧
          ∀ j, j ≠ physical owner → F.L j = S.L j ∧ F.R j = S.R j := by
  intro k index e B recordPorts owner share table outer physical
  let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
  let header := parentMoveHeaders r rowDirectory (rowRegisters 38)
  let place := (base.trans share).trans arena
  have away j (hj : j ∈ parentMoveReset r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer) : j ≠ rowSource := by
    rintro rfl
    exact (by decide : rowSource ∉ parentMoveReset ((Fin.castLEEmb (Nat.le_succ 38)).trans rowRegisters) rowDirectory
      (rowRegisters 38) rowCounters rowTemp rowBuffer) hj
  obtain ⟨copy,seed⟩ := installIdleControls outer parent place r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer
    (chart 4) (chart 5) (by decide) (fun _ _ => outside _ _) (fun i => by
      simp [place,(outside _ _).symm,parentChart,chartOff,chart.injective.ne (by decide : (4 : Fin 6) ≠ 5)])
  obtain ⟨code,setup,swaps,rate,run⟩ := framedInitializedIdlePack host base out apart ports baseOff outOff entry framed chain capacity swapRoom stage j arena chart chartOff
  let fan : Fin 1 ↪ Fin (B+T) := ⟨fun _ => recordPorts owner,fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨release,finish⟩ := releaseWindowBank outer arena fan
  let bankPort := scheduledRecordPorts physical
  let compact : Pr P Z Q prime U := compactOwner (physical owner) (bankPort 0) (bankPort 1)
  refine ⟨.seq (.seq (.seq copy code) release) compact,setup,swaps,rate,?_⟩
  intro p blocks pos rows label wide localRate leafRate smaller price W M inst x u S live words empty ht hs controls
  have mem i : header i ∈ parentMoveReset r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have shared : share (base rowSource) = recordPorts owner := Record.payloadBank_shared _ _
  have priv j (ne : j ≠ rowSource) : share (base j) ≠ recordPorts owner :=
    fun eq => ne (base.injective (share.injective (eq.trans shared.symm)))
  obtain ⟨v,A,n,start,user,paid,ctrl,left,frame⟩ := seed p u S controls
    (fun j hj => empty _ (priv j (away j hj))) ht hs
  have same j (off : ∀ i, place (header i) ≠ j) : A.L j = S.L j ∧ A.R j = S.R j :=
    ⟨congrFun left j,frame j off⟩
  have record l i : place (header i) ≠ physical l := by
    intro eq
    have h := arena.injective eq
    change share (base (header i)) = l.castAdd T at h
    rw [show share (base (header i)) = (base (header i)).natAdd B from
      Record.payloadBank_private _ _ _ (base.injective.ne (away _ (mem i)))] at h
    have v := congrArg Fin.val h
    simp only [Fin.val_natAdd,Fin.val_castAdd] at v
    omega
  have kept := same _ (record owner)
  have ownerLive : RecordPayload (physical owner) (fun _ => blank) 0 x A := by
    intro j
    rw [kept.1,kept.2]
    exact live j
  have vacant h (ne : share h ≠ recordPorts owner) (off : ∀ i, base (header i) ≠ h) :
      A.L (arena (share h)) = [] ∧ A.R (arena (share h)) = [] := by
    have k := same _ (fun i eq => off i (share.injective (arena.injective eq)))
    exact ⟨k.1.trans (empty _ ne).1,k.2.trans (empty _ ne).2⟩
  have chartFrame j := same (chart j) (fun _ => chartOff _ _)
  obtain ⟨z,D,m,y,exec,zu,bill,out,_,_,read,ext⟩ := run p blocks pos rows label wide localRate leafRate smaller x v A ownerLive
    (fun i => (chartFrame _).2.trans (words i)) (fun j ne => by
      have k := same _ (record j)
      have blank := empty _ (recordPorts.injective.ne (fun eq => ne (congrArg Fin.val eq)))
      exact ⟨k.1.trans blank.1,k.2.trans blank.2⟩)
    ((chartFrame _).2.trans ht) ((chartFrame _).2.trans hs)
    ⟨ctrl,fun l off => vacant l (fun eq => off ⟨56,(share.injective (eq.trans shared.symm)).symm⟩)
      (fun h eq => by apply off; subst l; fin_cases h <;> exact ⟨_,rfl⟩)⟩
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
    dsimp only [M,W,price,index,B,CutoffNodeInput.cells]
    omega
  · intro j
    rw [hl,hr,sub_zero,encodedOwnerCell,readAt_nil_left,putWord_blank_zero]
  · simp [hl,hr,xs,cleanupWeight,CutoffNodeInput.cells]
  · intro j ne
    simpa only [G,Function.update_of_ne ne] using rest j (fun _ => ne.symm)

end IntegerMultBounds.MathlibTM2.M6.BitNode
