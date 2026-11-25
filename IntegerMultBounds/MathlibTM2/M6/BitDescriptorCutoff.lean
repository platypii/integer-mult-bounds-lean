module

public import IntegerMultBounds.MathlibTM2.M6.BitDescriptorIntervalEntry

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Preserve the interval execution contract when the caller keeps the 72
public tapes fixed and places the private workspace in a larger bank. -/
theorem IntervalWorkerExec.place {P R U : Type} {N M Q : ℕ}
    (bank : Fin (72+N) ↪ Fin (72+M)) (label : P → R)
    (body : P → Pr P (72+N) Q prime U) (host : R → Pr R (72+M) Q prime U)
    (calls : ∀ f, host (label f) = embProg bank label (body f))
    (front : ∀ i : Fin 72, bank (i.castAdd N) = i.castAdd M)
    {entry lane a W price cut} (run : IntervalWorkerExec body entry lane a W price cut) :
    IntervalWorkerExec host (label entry) lane a W price cut := by
  intro word u S radix suffix unit clock cutoff payload fields left spare empty
  have privateBank (k : Fin N) : ∃ j : Fin M, bank (k.natAdd 72) = j.natAdd 72 := by
    generalize eq : bank (k.natAdd 72) = t
    induction t using Fin.addCases with
    | left j =>
      have h := congrArg Fin.val (bank.injective (eq.trans (front j).symm))
      change 72+k.val = j.val at h
      omega
    | right j => exact ⟨j,rfl⟩
  obtain ⟨z,F,t,exec,paid,user,out,frame⟩ := run word (embDn bank u) (embStk bank S)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using radix)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using suffix)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using unit)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using clock)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using cutoff)
    (by simpa only [RecordPayload,embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using payload)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using fields)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using left)
    (by simpa only [embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using spare)
    (by intro k; obtain ⟨j,eq⟩ := privateBank k; simpa only [embStk,Function.comp_apply,eq] using empty j)
  obtain ⟨b,G,ran,_,same,view,off⟩ := exec_emb bank.injective calls exec u rfl S rfl
  subst F
  refine ⟨b,G,t,calls entry ▸ ran,CleanupBound.place bank off paid,same.trans user,?_,?_⟩
  · simpa only [RecordPayload,embStk,Fin.castAddEmb_apply,Function.comp_apply,front] using out
  · intro j away
    by_cases hit : ∃ k, bank k = j
    · obtain ⟨k,rfl⟩ := hit
      exact frame k (fun eq => away ((congrArg bank eq).trans (front 24)))
    · exact off j (fun k eq => hit ⟨k,eq⟩)

noncomputable def widthTest {P U : Type} {T Q : ℕ} (r : Fin 7 ↪ Fin T) : Pr P T Q prime U :=
  (bcopy (r 0) (r 2) (r 3) (r 4)).seq ((bwiden (r 2) (r 1) (r 3) (r 4) (r 5)).seq
    ((blt (r 1) (r 2) (r 3) (r 4) (r 5) (r 6)).seq (bclear (r 2))))

/-- Compare the saved cutoff with field three of the lane descriptor. Both input
words and every scratch stack are restored before the selected branch runs. -/
theorem widthTest_exec {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 7 ↪ Fin T) :
    ∀ (lane : Descriptor) L cutoff, lane.width.size ≤ L → cutoff < 2^L →
    ∀ u S, S.R (r 0) = (Routines.hdr lane 3).map bitSymbol → S.R (r 1) = binSyms L cutoff →
      (∀ j : Fin 7, 2 ≤ j.val → S.R (r j) = []) →
      ∃ z n, z.user = u.user ∧ z.scan (r 6) = bitSymbol (decide (cutoff < lane.width)) ∧
        n ≤ 28*L+34 ∧ Exec body (widthTest r) (mk u S) n (mk z S) := by
  intro lane L cutoff fits cutFits u S header cut empty
  have width : S.R (r 0) = binSyms lane.width.size lane.width :=
    header.trans (canonicalBits_symbols lane.width)
  obtain ⟨v,vu,copy⟩ := bcopy_exec body (a := r 0) (c := r 2) (t₁ := r 3) (t₂ := r 4)
    (by simp) u S (empty 3 (by decide)) (empty 4 (by decide))
  rw [width,empty 2 (by decide),List.append_nil,length_binSyms] at copy
  let D := {S with R := Function.update S.R (r 2) (binSyms lane.width.size lane.width)}
  obtain ⟨a,av,pad⟩ := bwiden_exec body (a := r 2) (wR := r 1) (cnt := r 3) (t₁ := r 4) (t₂ := r 5)
    (by simp) fits (Nat.size_le.mp (le_refl lane.width.size)) v D (by simp [D]) (by simp [D,cut])
    (by simpa [D] using empty 3 (by decide)) (by simpa [D] using empty 4 (by decide))
    (by simpa [D] using empty 5 (by decide))
  let E := {D with R := Function.update D.R (r 2) (binSyms L lane.width)}
  obtain ⟨b,ba,flag,_,test⟩ := blt_exec body (a := r 1) (b := r 2) (tx := r 3) (ty := r 4)
    (tz := r 5) (cy := r 6) (by simp) (by simp) (by simp) cutFits (Nat.size_le.mp fits) a E
    (by simpa [E,D] using cut) (by simp [E]) (by simpa [E,D] using empty 3 (by decide))
    (by simpa [E,D] using empty 4 (by decide)) (by simpa [E,D] using empty 5 (by decide))
  obtain ⟨z,zb,scan,clear⟩ := bclear_exec (body := body) (r 2) b E
  have len : (E.R (r 2)).length = L := by simp [E]
  rw [len] at clear
  have reset : Function.update S.R (r 2) [] = S.R := by rw [← empty 2 (by decide),Function.update_eq_self]
  refine ⟨z,_,zb.trans (ba.trans (av.trans vu)),(congrFun scan _).trans flag,?_,
    (copy.seq (pad.seq (test.seq clear))).cast rfl ?_⟩
  · omega
  · simp [E,D,reset]

def widthPorts (N : ℕ) : Fin 7 ↪ Fin (72+N) :=
  let ports : Fin 7 ↪ Fin 72 := ⟨![IntervalDescriptor.descriptorPorts 3,6,59,60,61,62,63],by decide⟩
  ports.trans (Fin.castAddEmb N)

noncomputable def cutoffProgram {P U : Type} {N Q : ℕ} (active leaf : Pr P (72+N) Q prime U) :=
  let r := widthPorts N
  (widthTest r).seq (.cond (fun z => symBit (z.scan (r 6))) active leaf)

/-- Dispatch on the live descriptor without consuming the words needed by the
recursive or stopped program. Only the selected branch is charged. -/
theorem cutoffProgram_exec {N Q : ℕ} {P U : Type} (body : P → Pr P (72+N) Q prime U)
    (active leaf : P) :
    ∀ (entry : P), body entry = cutoffProgram (body active) (body leaf) → ∀ lane a W L cutoff activePrice leafPrice,
      lane.width.size ≤ L → cutoff < 2^L →
      (cutoff < lane.width → IntervalWorkerExec body active lane a W activePrice (binSyms L cutoff)) →
      (lane.width ≤ cutoff → IntervalWorkerExec body leaf lane a W leafPrice (binSyms L cutoff)) →
      IntervalWorkerExec body entry lane a W
        ((28*L+35)+(if cutoff < lane.width then activePrice else leafPrice)) (binSyms L cutoff) := by
  let bank := Fin.castAddEmb N (n := 72)
  let ports : Fin 7 ↪ Fin 72 := ⟨![IntervalDescriptor.descriptorPorts 3,6,59,60,61,62,63],by decide⟩
  let r := ports.trans bank
  have run := widthTest_exec body r
  intro entry installed lane a W L cutoff activePrice leafPrice fits bound large small word u S radix suffix unit clock cut input fields left free privateBank
  have scratch (j : Fin 7) (hj : 2 ≤ j.val) : S.R (r j) = [] := by
    have inside := (by decide : ∀ j : Fin 7, 2 ≤ j.val → 59 ≤ (ports j).val ∧ (ports j).val ≤ 65) j hj
    exact free _ inside.1 inside.2
  obtain ⟨v,m,user,flag,cost,compare⟩ := run lane L cutoff fits bound u S (fields 3).2 cut scratch
  rw [installed]
  by_cases h : cutoff < lane.width
  · obtain ⟨z,F,n,exec,paid,same,out,frame⟩ := large h word v S radix suffix unit clock cut input fields left free privateBank
    refine ⟨z,F,_,compare.seq (Exec.cond_true (by change symBit (v.scan (r 6)) = _; simp [flag,h]) exec),?_,same.trans user,out,frame⟩
    intro js unique
    specialize paid js unique
    rw [ite_eq_left h]
    omega
  · obtain ⟨z,F,n,exec,paid,same,out,frame⟩ := small (Nat.le_of_not_gt h) word v S radix suffix unit clock cut input fields left free privateBank
    refine ⟨z,F,_,compare.seq (Exec.cond_false (by change symBit (v.scan (r 6)) = _; simp [flag,h]) exec),?_,same.trans user,out,frame⟩
    intro js unique
    specialize paid js unique
    rw [ite_eq_right h]
    omega

theorem descriptorCutoffTest {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 7 ↪ Fin T) :
    ∃ code : Pr P T Q prime U, ∀ (lane : Descriptor) L cutoff, lane.width.size ≤ L → cutoff < 2^L →
    ∀ u S, S.R (r 0) = (Routines.hdr lane 3).map bitSymbol → S.R (r 1) = binSyms L cutoff →
      (∀ j : Fin 7, 2 ≤ j.val → S.R (r j) = []) →
      ∃ z n, z.user = u.user ∧ z.scan (r 6) = bitSymbol (decide (cutoff < lane.width)) ∧
        n ≤ 28*L+34 ∧ Exec body code (mk u S) n (mk z S) := by
  exact ⟨widthTest r,widthTest_exec body r⟩

theorem descriptorIntervalDispatch {N Q : ℕ} {P U : Type} (body : P → Pr P (72+N) Q prime U)
    (active leaf : P) :
    ∃ code, ∀ (entry : P), body entry = code → ∀ lane a W L cutoff activePrice leafPrice,
      lane.width.size ≤ L → cutoff < 2^L →
      (cutoff < lane.width → IntervalWorkerExec body active lane a W activePrice (binSyms L cutoff)) →
      (lane.width ≤ cutoff → IntervalWorkerExec body leaf lane a W leafPrice (binSyms L cutoff)) →
      IntervalWorkerExec body entry lane a W
        ((28*L+35)+(if cutoff < lane.width then activePrice else leafPrice)) (binSyms L cutoff) := by
  exact ⟨cutoffProgram (body active) (body leaf),cutoffProgram_exec body active leaf⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
