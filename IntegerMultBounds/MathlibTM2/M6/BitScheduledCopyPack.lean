module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledCopyTranspose
public import IntegerMultBounds.MathlibTM2.M6.BitIntervalPack
import IntegerMultBounds.MathlibTM2.Host.ClosedProgramStock

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Run both physical field permutations around a packed COPY child. The
returned record is transposed in interval order and the swap workspace is free. -/
theorem scheduledCopyPack [M8.Machine.Net] {P U : Type} {T Q : ℕ}
    (body : P → Pr P T Q prime U) (worker : Pr P T Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (capacity : rowSwapBlock.states ≤ Q) :
    ∃ (code : Pr P T Q prime U) (setup swaps rate : ℕ), ∀ (p : CutoffNodeInput) stage phase j {eligible : Fin nodeChildren5.length → Prop} (op : BandMoveAt p eligible),
      op.index = copyChildPosition (stage,phase,j) →
      let W := p.stageWidth
      let M := prime^(p.w+1)
      let lane := phaseIntervalChild 0 7 (p.w+1) W
      let size := phaseIntervalChild_volume (by decide : 0 ≤ 7) (by decide : 7 ≤ 8) (p.w+1) W
      let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := 16)
        (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
      let clean := fun S : Stacks T prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val →
        S.L (ports k) = [] ∧ S.R (ports k) = []
      ∀ record dest q price (privateReady : Stacks T prime → Prop),
      (∀ {S F}, (∀ j, (∀ i, ports i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) →
        privateReady S → privateReady F) →
      (∀ (x : Fin p.cells → ZMod 2) u S, ready record dest q (fun i => x (i.cast p.stageCells)) S →
        clean S → privateReady S → ∃ v F n, Exec body worker (mk u S) n (mk v F) ∧ v.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L ((scheduledRecordPorts ports) 24)) (S.R ((scheduledRecordPorts ports) 24))) ∧
        ready record dest q (fun i => op.apply x (i.cast p.stageCells)) F ∧ clean F ∧ privateReady F) →
      ∀ (input : Fin (volume prime lane) → ZMod 2) u S,
        ready record dest q (fun i => input (i.cast size.symm)) S → clean S → privateReady S →
        ∃ v F n, Exec body code (mk u S) n (mk v F) ∧ v.user = u.user ∧
          CleanupBound S F n (price+3*cleanupWeight (S.L ((scheduledRecordPorts ports) 24)) (S.R ((scheduledRecordPorts ports) 24))+
            rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
          ready record dest q (fun i => Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) input (i.cast size.symm)) F ∧ clean F ∧ privateReady F := by
  let pack (is : List ℕ) : Pr Empty T Q prime U := statePlacedNormalized ports capacity swapStates_pos Empty.elim (packSchedule 16 is)
  let order := intervalPackSchedule 0 7 1
  obtain ⟨setup,swaps,bound⟩ := intervalPassTime_le U 0 7 8 (by decide)
  let lift : Pr Empty T Q prime U → Pr P T Q prime U := stateMapProg id id (Empty.elim : Empty → P)
  let enter := pack order
  let leave := pack order.reverse
  let before := 1+6*Fast.Main.mnProgPush enter
  let after := 1+6*Fast.Main.mnProgPush leave
  refine ⟨(lift enter).seq (worker.seq (lift leave)),setup,swaps,4*before+after,?_⟩
  intro p stage phase j eligible op index W M lane size ready clean record dest q price privateReady keep call input u S stored free fresh
  have pos : 0 < W := by
    have cells : 0 < p.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
      (Nat.mul_pos p.idlePositive (by decide))
    rw [← p.stageCells] at cells
    exact Nat.pos_of_mul_pos_left cells
  let e := packedChildPosition lane size
  let f := e.trans (finCongr p.stageCells)
  let x := input ∘ f.symm
  obtain ⟨a,D,t,user,time,forward,loaded,scratch,frame⟩ := intervalForward_exec capacity ports (P := Empty) Empty.elim 0 7
    (by decide) (by decide : 7 ≤ 8) p.w W pos u S record dest q input stored free
  obtain ⟨b,E,m,exec,same,paid,returned,empty,valid⟩ := call x a D loaded scratch (keep frame fresh)
  let y := Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) input
  have aligned (i) : op.apply x (Fin.cast p.stageCells i) = y (e.symm i) := by
    have h := copyPackedTranspose p stage phase j op index x (e.symm i)
    have cancel : x ∘ f = input := funext (fun k => congrArg input (f.symm_apply_apply k))
    change op.apply x (f (e.symm i)) = Shared50RecursiveNodeRows.transpose _ (x ∘ f) (e.symm i) at h
    simpa only [f,Equiv.trans_apply,Equiv.apply_symm_apply,finCongr_apply,cancel] using h
  obtain ⟨z,F,n,zu,backTime,back,out,clear,off⟩ := intervalReturn_exec capacity ports (P := Empty) Empty.elim 0 7
    (by decide) (by decide : 7 ≤ 8) p.w W pos b E record dest q y
    (by change ready record dest q (y ∘ e.symm) E; rw [← show (fun i => op.apply x (i.cast p.stageCells)) = y ∘ e.symm from funext aligned]; exact returned) empty
  have cost := bound p.w W pos
  change _ ≤ 1+(setup+swaps*swapVolumeRate p.w)*((prime^(p.w+1))^16*p.stageWidth) at cost
  rw [p.stageCells] at cost
  have raised {code : Pr Empty T Q prime U} {a b n} (run : Exec Empty.elim code a n b) :=
    stateMap_exec id id (fun _ => rfl) Empty.elim (body' := body) (fun e => nomatch e) run
  have first : CleanupBound S D t (before*t) := nativeCleanupBound forward (WordCmd.empty_native enter)
  have last : CleanupBound E F n (after*n) := nativeCleanupBound back (WordCmd.empty_native leave)
  let target := (scheduledRecordPorts ports) 24
  have growth := first [target] (by simp)
  change t+(cleanupWeight (D.L target) (D.R target)+0) ≤
    (cleanupWeight (S.L target) (S.R target)+0)+before*t at growth
  have maxT := Nat.mul_le_mul_left before (time.trans cost)
  have maxN := Nat.mul_le_mul_left after (backTime.trans cost)
  refine ⟨z,F,_,(raised forward).seq (exec.seq (raised back)),zu.trans (same.trans user),?_,out,clear,keep off valid⟩
  intro js nd
  apply ((first.seq (paid.seq last)) js nd).trans
  apply Nat.add_le_add_left
  rw [Nat.add_mul (4*before) after,Nat.mul_assoc 4 before]
  change before*t+(price+3*cleanupWeight (D.L target) (D.R target)+after*n) ≤
    price+3*cleanupWeight (S.L target) (S.R target)+_
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
