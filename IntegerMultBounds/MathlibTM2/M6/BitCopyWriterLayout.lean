module

public import IntegerMultBounds.MathlibTM2.M6.BitCopyBasisInterval

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout M8.Machine.Segments
open Shared50ModularControl (prime)

local notation "B" => rowSwapBlock.tapes+35

/-- The ordinary record and basis writer agrees with the installed window image
except for extra right-stack headers supplied by the parent. -/
theorem copyWriterLayout [M8.Machine.Net] {T L k : ℕ} (ports : Fin B ↪ Fin T)
    (place : Fin T ↪ Fin L) (fan : Fin k ↪ Fin L)
    (A C : List (FlatCoordinateSchedule.Op 16))
    (ra : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
    (rb : Fin (FlatCoordinateCleanSchedule.tapeCount C) ↪ Fin L)
    (pa : ∀ i j, place i ≠ ra j) (pb : ∀ i j, place i ≠ rb j) (ab : ∀ i j, ra i ≠ rb j)
    (fa : ∀ i j, fan i ≠ ra j) (fb : ∀ i j, fan i ≠ rb j)
    (priv : ∀ j : Fin B, j.val ≠ 24 → ∀ i, fan i ≠ place (ports j))
    (payload : ∀ j : Fin B, j.val = 24 → ∃ i, fan i = place (ports j)) :
    let ext := Fin.castAddEmb 2 (n := L)
    let regs := (ports.trans place).trans ext
    ∃ layout : WorkerBasisLayout regs, layout.OwnerTapes (fan.trans ext) ∧
    ∀ w W record (worker : Stacks T prime) (localSeed : Stacks (L+2) prime) (extra : Fin T → Prop),
    let X := moveRecordSeed w W record [] []
    let all := recordBasisStacks place ra rb worker (basisHeaderStacks A (w+1) W) (basisHeaderStacks C (w+1) W)
    (∀ i, worker.L (ports i) = X.L i ∧ worker.R (ports i) = X.R i) →
    (∀ i, (∀ j, ports j ≠ i) → worker.L i = [] ∧ (¬extra i → worker.R i = [])) →
    (embStk ext localSeed).L = all.L → (embStk ext localSeed).R = all.R →
    (∀ j : Fin 2, localSeed.L (j.natAdd L) = [] ∧ localSeed.R (j.natAdd L) = []) →
    let written := layout.seed w W record
    ∀ i, written.L i = localSeed.L i ∧ ((∀ j, extra j → ext (place j) ≠ i) → written.R i = localSeed.R i) ∧
      ((∃ j, extra j ∧ ext (place j) = i) → (∀ j, regs j ≠ i) → written.R i = []) := by
  intro ext regs
  let rev := ra.trans ext
  let fwd := rb.trans ext
  let layout : WorkerBasisLayout regs := ⟨A,C,rev,fwd,fun i j => ext.injective.ne (pa _ _),
    fun i j => ext.injective.ne (pb _ _),fun i j => ext.injective.ne (ab _ _)⟩
  refine ⟨layout,⟨fun j ne i => ext.injective.ne (priv j ne i),?_,
    fun j i => ext.injective.ne (fa i j),fun j i => ext.injective.ne (fb i j)⟩,?_⟩
  · intro j eq
    obtain ⟨i,h⟩ := payload j eq
    exact ⟨i,congrArg ext h⟩
  intro w W record worker localSeed extra X all data unused hl hr empty written
  let Y := basisHeaderStacks A (w+1) W
  let Z := basisHeaderStacks C (w+1) W
  obtain ⟨wx,wy,wz⟩ := recordBasisStacks_banks regs rev fwd layout.reverseOff layout.forwardOff layout.separate X Y Z
  obtain ⟨ax,ay,az⟩ := recordBasisStacks_banks place ra rb pa pb ab worker Y Z
  have localAt i : localSeed.L (ext i) = all.L i ∧ localSeed.R (ext i) = all.R i :=
    ⟨congrFun hl i,congrFun hr i⟩
  have blank i (pr : ∀ j, regs j ≠ i) (ar : ∀ j, rev j ≠ i) (br : ∀ j, fwd j ≠ i) :
      written.L i = [] ∧ written.R i = [] := by
    simp only [written,WorkerBasisLayout.seed,layout,recordBasisStacks,embExt_off _ _ pr,embExt_off _ _ ar,embExt_off _ _ br,and_self]
  have placed i : written.L (ext i) = localSeed.L (ext i) ∧
      ((∀ j, extra j → ext (place j) ≠ ext i) → written.R (ext i) = localSeed.R (ext i)) := by
    obtain ⟨ll,rr⟩ := localAt i
    rw [ll,rr]
    by_cases port : ∃ j, place j = i
    · obtain ⟨j,rfl⟩ := port
      by_cases rec : ∃ k, ports k = j
      · obtain ⟨k,rfl⟩ := rec
        exact ⟨(wx k).1.trans ((data k).1.symm.trans (ax _).1.symm),fun _ =>
          (wx k).2.trans ((data k).2.symm.trans (ax _).2.symm)⟩
      · have miss k := fun e => rec ⟨k,e⟩
        obtain ⟨l,r⟩ := blank _ (fun k => ext.injective.ne (place.injective.ne (miss k)))
          (fun k => ext.injective.ne (pa j k).symm) (fun k => ext.injective.ne (pb j k).symm)
        obtain ⟨wl,wr⟩ := unused j miss
        exact ⟨l.trans (wl.symm.trans (ax j).1.symm),fun off => r.trans ((wr (fun h => off j h rfl)).symm.trans (ax j).2.symm)⟩
    · by_cases hit : ∃ j, ra j = i
      · obtain ⟨j,rfl⟩ := hit
        exact ⟨(wy j).1.trans (ay j).1.symm,fun _ => (wy j).2.trans (ay j).2.symm⟩
      · by_cases other : ∃ j, rb j = i
        · obtain ⟨j,rfl⟩ := other
          exact ⟨(wz j).1.trans (az j).1.symm,fun _ => (wz j).2.trans (az j).2.symm⟩
        · have mp j := fun e => port ⟨j,e⟩
          have ma j := fun e => hit ⟨j,e⟩
          have mb j := fun e => other ⟨j,e⟩
          obtain ⟨l,r⟩ := blank _ (fun j => ext.injective.ne (mp (ports j)))
            (fun j => ext.injective.ne (ma j)) (fun j => ext.injective.ne (mb j))
          simp only [all,recordBasisStacks,embExt_off _ _ mp,embExt_off _ _ ma,embExt_off _ _ mb]
          exact ⟨l,fun _ => r⟩
  intro i
  have fresh : (∃ j, extra j ∧ ext (place j) = i) → (∀ j, regs j ≠ i) → written.R i = [] := by
    rintro ⟨j,_,rfl⟩ outside
    exact (blank _ outside (fun k => ext.injective.ne (pa j k).symm) (fun k => ext.injective.ne (pb j k).symm)).2
  suffices h : written.L i = localSeed.L i ∧ ((∀ j, extra j → ext (place j) ≠ i) → written.R i = localSeed.R i) from
    ⟨h.1,h.2,fresh⟩
  refine Fin.addCases placed (fun j => ?_) i
  have off (k : Fin L) : ext k ≠ j.natAdd L := by
    intro eq
    have e := congrArg Fin.val eq
    change k.val = L+j.val at e
    omega
  obtain ⟨l,r⟩ := blank _ (fun k => off _) (fun k => off _) (fun k => off _)
  exact ⟨l.trans (empty j).1.symm,fun _ => r.trans (empty j).2.symm⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
