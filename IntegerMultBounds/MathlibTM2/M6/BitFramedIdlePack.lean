module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideNode

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedIdlePackNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Run one idle directory entry through the framed recursive row machine. -/
theorem framedIdlePack {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (stage : Fin 9) (j : Fin idleCopies.length) :
    let k := idleCopies[j.val].2
    let index := idleDirectoryIndex (stage,j)
    let e := idleInterval stage k
    let B := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (base rowSource)
    let table := fun f => embProg share id (host f)
    ∃ (code : Pr P (B+T) Q prime U) (setup swaps rate : ℕ),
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
      let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := 128)
        (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
      let clean := fun S : Stacks (B+T) prime => ∀ k : Fin B, 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
      ∀ record dest q (x : Fin (M^128*W) → ZMod 2) u S,
        ready record dest q x S → clean S → valid (embStk share S) →
        ∃ z F n y, Exec table code (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n (price+3*cleanupWeight (S.L (ports owner)) (S.R (ports owner))+
            rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
          ready record dest q y F ∧ clean F ∧ valid (embStk share F) ∧
          parentIntervalRead stage k (p.w+1) W x y := by
  intro k index e B recordPorts owner share table
  have ordered := Nat.succ_le_succ (idleBounds stage k).1
  have fits := Nat.succ_le_succ (idleBounds stage k).2
  have rank : nodeChildren5[index.val] = (e.2+1)-(e.1+1) := by
    rw [Nat.add_sub_add_right]
    exact idleDirectoryIndex_rank stage j
  obtain ⟨worker,code,setup,swaps,rate,build⟩ := scheduledRowIntervalPayload host base out apart ports baseOff outOff
    entry framed chain capacity swapRoom index (e.1+1) (e.2+1) 64 (by decide) ordered fits rank
    (fun p => p.idleWidth*142080) (fun p => Nat.mul_pos p.idlePositive (by decide)) (fun _ => rfl)
  refine ⟨code,setup,swaps,rate,?_⟩
  intro p blocks pos rows label wide D R smaller valid price W M inst ready clean record dest q x u S stored free privateReady
  obtain ⟨op,_,compile,transfer,childRun⟩ := build p blocks pos rows label wide D R smaller
  have execute := compile record dest q price valid (fun same => transfer (fun k h => ⟨(same k h).1.symm,(same k h).2.symm⟩)) childRun
  let size := intervalChild_volume ordered fits (p.w+1) W
  let input := fun k => x (Fin.cast size k)
  obtain ⟨z,F,n,exec,user,bill,out,empty,ctrl⟩ := execute input u S
    (by simpa only [input,Fin.cast_cast,Fin.cast_refl,id_eq] using stored) free privateReady
  refine ⟨z,F,n,_,exec,user,bill,out,empty,ctrl,?_⟩
  intro k
  simp only [Fin.cast_cast,Fin.cast_refl,id_eq]
  rfl

end IntegerMultBounds.MathlibTM2.M6.BitNode
