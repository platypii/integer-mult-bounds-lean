module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledCopyTranspose
public import IntegerMultBounds.MathlibTM2.M6.BitIntervalPack
import IntegerMultBounds.MathlibTM2.Host.ClosedProgramStock

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- The packed state is reached by the forward coordinate permutation. -/
def IntervalPackedFrom [M8.Machine.Net] (U : Type) {T Q : ℕ} (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (capacity : rowSwapBlock.states ≤ Q) (lo hi axes w W : ℕ) (S F : Stacks T prime) : Prop :=
  ∃ (u v : HS T Q prime U) (n : ℕ), n ≤ intervalPassTime U lo hi w W axes ∧ Exec (P := Empty) Empty.elim
    (statePlacedNormalized ports capacity swapStates_pos Empty.elim
      (packSchedule (axes+axes) (intervalPackSchedule lo (hi-lo) (axes-hi+lo)))) (mk u S) n (mk v F)

/-- Run both physical field permutations around a packed interval child. The
returned record is transposed in interval order and the swap workspace is free. -/
theorem scheduledIntervalPack [M8.Machine.Net] {P U : Type} {T Q : ℕ}
    (worker : Pr P T Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (capacity : rowSwapBlock.states ≤ Q)
    (lo hi axes : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ axes) (positive : 0 < axes) :
    ∃ (code : Pr P T Q prime U) (setup swaps rate : ℕ), ∀ (body : P → Pr P T Q prime U) (p : CutoffNodeInput) {eligible : Fin nodeChildren5.length → Prop} (op : BandMoveAt p eligible),
      ∀ W, 0 < W →
      let M := prime^(p.w+1)
      (cells : M^(axes+axes)*W = p.cells) →
      let lane := phaseIntervalChild lo hi (p.w+1) W axes
      op.record.width = lane.width →
      let size := intervalChild_volume ordered fits (p.w+1) W
      let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := axes+axes)
        (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
      let clean := fun S : Stacks T prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val →
        S.L (ports k) = [] ∧ S.R (ports k) = []
      ∀ record dest q price (privateReady packedReady privateDone : Stacks T prime → Prop),
      (∀ {S F}, (∀ j, (∀ i, ports i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) →
        IntervalPackedFrom U ports capacity lo hi axes p.w W S F → privateReady S → packedReady F) →
      (∀ {S F}, (∀ j, (∀ i, ports i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) →
        privateDone S → privateDone F) →
      (∀ (x : Fin p.cells → ZMod 2) u S, ready record dest q (fun i => x (i.cast cells)) S →
        clean S → packedReady S → ∃ v F n, Exec body worker (mk u S) n (mk v F) ∧ v.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L ((scheduledRecordPorts ports) 24)) (S.R ((scheduledRecordPorts ports) 24))) ∧
        ready record dest q (fun i => op.apply x (i.cast cells)) F ∧ clean F ∧ privateDone F) →
      ∀ (input : Fin (volume prime lane) → ZMod 2) u S,
        ready record dest q (fun i => input (i.cast size.symm)) S → clean S → privateReady S →
        ∃ v F n, Exec body code (mk u S) n (mk v F) ∧ v.user = u.user ∧
          CleanupBound S F n (price+3*cleanupWeight (S.L ((scheduledRecordPorts ports) 24)) (S.R ((scheduledRecordPorts ports) 24))+
            rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
          ready record dest q (fun i => Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) input (i.cast size.symm)) F ∧ clean F ∧ privateDone F := by
  let pack (is : List ℕ) : Pr Empty T Q prime U := statePlacedNormalized ports capacity swapStates_pos Empty.elim (packSchedule (axes+axes) is)
  let order := intervalPackSchedule lo (hi-lo) (axes-hi+lo)
  obtain ⟨setup,swaps,bound⟩ := intervalPassTime_le U lo hi axes positive
  let lift : Pr Empty T Q prime U → Pr P T Q prime U := stateMapProg id id (Empty.elim : Empty → P)
  let enter := pack order
  let leave := pack order.reverse
  let before := 1+6*Fast.Main.mnProgPush enter
  let after := 1+6*Fast.Main.mnProgPush leave
  refine ⟨(lift enter).seq (worker.seq (lift leave)),setup,swaps,4*before+after,?_⟩
  intro body p eligible op W pos M cells lane width size ready clean record dest q price privateReady packedReady privateDone keep finish call input u S stored free fresh
  let e := packedChildPosition lane size
  let f := e.trans (finCongr cells)
  let x := input ∘ f.symm
  obtain ⟨a,D,t,user,time,forward,loaded,scratch,frame⟩ := intervalForward_exec capacity ports (P := Empty) Empty.elim lo hi
    ordered fits p.w W pos u S record dest q input stored free
  obtain ⟨b,E,m,exec,same,paid,returned,empty,valid⟩ := call x a D loaded scratch (keep frame ⟨u,a,t,time,forward⟩ fresh)
  let y := Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) input
  have aligned (i) : op.apply x (Fin.cast cells i) = y (e.symm i) := by
    have h := op.packedTranspose lane (size.trans cells) width x (e.symm i)
    have cancel : x ∘ f = input := funext (fun k => congrArg input (f.symm_apply_apply k))
    change op.apply x (f (e.symm i)) = Shared50RecursiveNodeRows.transpose _ (x ∘ f) (e.symm i) at h
    simpa only [f,Equiv.trans_apply,Equiv.apply_symm_apply,finCongr_apply,cancel] using h
  obtain ⟨z,F,n,zu,backTime,back,out,clear,off⟩ := intervalReturn_exec capacity ports (P := Empty) Empty.elim lo hi
    ordered fits p.w W pos b E record dest q y
    (by change ready record dest q (y ∘ e.symm) E; rw [← show (fun i => op.apply x (i.cast cells)) = y ∘ e.symm from funext aligned]; exact returned) empty
  have cost := bound p.w W pos
  change _ ≤ 1+(setup+swaps*swapVolumeRate p.w)*((prime^(p.w+1))^(axes+axes)*W) at cost
  rw [cells] at cost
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
  refine ⟨z,F,_,(raised forward).seq (exec.seq (raised back)),zu.trans (same.trans user),?_,out,clear,finish off valid⟩
  intro js nd
  apply ((first.seq (paid.seq last)) js nd).trans
  apply Nat.add_le_add_left
  rw [Nat.add_mul (4*before) after,Nat.mul_assoc 4 before]
  change before*t+(price+3*cleanupWeight (D.L target) (D.R target)+after*n) ≤
    price+3*cleanupWeight (S.L target) (S.R target)+_
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
