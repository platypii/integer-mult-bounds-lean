module

public import IntegerMultBounds.MathlibTM2.M6.BitBorrowedWindows
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)
open RecursiveInterchangeLayout Certificates.PR589

/-- Pack the scheduled coordinates and return compact owners for the wide invocation.
The cost of compaction is charged to the owner weights before packing. -/
theorem compactWideChanges [M8.Machine.Net] {T Q : ℕ} {P U : Type}
    (changes : List (Fin 142081 × Option (Fin 56) × Option (Fin 56))) (fan : Fin (142081+2) ↪ Fin T)
    (capacity : columnCapacity ≤ Q) (outer : P → Pr P ((T+273)+LeafCore.small) Q prime U) :
    let bank := Fin.castAddEmb 273 (n := T)
    let scratch := Fin.castAddEmb LeafCore.small (n := T+273)
    let full := (fan.trans bank).trans scratch
    ∃ (rate : ℝ) (pack : Pr P ((T+273)+LeafCore.small) Q prime U), ∀ w B K : ℕ,
      let W := B*prime^(64*(w*64))*K
      let V := (prime^w)^16*((prime^w)^112*B*prime^(64*(w*64))*K)
      0 < V → ∀ (data : Fin 142081 → Fin V → ZMod 2) u S,
      (∀ i j, S.R (scratch (borrowedHeaders T i j)) =
        (Routines.hdr (helperAdjacentView w 1 W i) j).map bitSymbol) →
      HelperFan full data S →
      (∀ j : Fin LeafCore.small, S.L (j.natAdd (T+273)) = [] ∧ S.R (j.natAdd (T+273)) = []) →
      (∀ i : Fin 142081, let j := full (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
      ∃ v D k x, v.user = u.user ∧ Exec outer pack (mk u S) k (mk v D) ∧
        CleanupBound S D k (⌈rate*((V : ℝ)*((max 1 w : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
          142081*(2*V+4+14*V+19)+1) ∧ HelperFan full x D ∧
        HelperLabelTrace w 1 W changes data x ∧
        (∀ i : Fin 142081, let j := full (i.castAdd 2); cleanupWeight (D.L j) (D.R j) = 2*V+4) ∧
        (∀ j : Fin (T+273), (∀ o : Fin 142081, j ≠ bank (fan (o.castAdd 2))) →
          D.L (scratch j) = S.L (scratch j) ∧ D.R (scratch j) = S.R (scratch j)) ∧
        ∀ j : Fin LeafCore.small, D.L (j.natAdd (T+273)) = [] ∧ D.R (j.natAdd (T+273)) = [] := by
  intro bank scratch full
  obtain ⟨rate,pack,run⟩ := archivedChangesWithCharge changes fan capacity outer
  have room : 2 ≤ LeafCore.small := by
    simp only [LeafCore.small,M8.Machine.ArbitraryWidthOriginalZeroBranch.count,M8.Machine.ArbitraryWidthOriginalZeroBranch.highCount]
    omega
  let pad := Fin.castLEEmb room
  let tmp := (pad 0).natAdd (T+273)
  let buf := (pad 1).natAdd (T+273)
  have apart (i : Fin (142081+2)) (j : Fin LeafCore.small) : full i ≠ j.natAdd (T+273) := by
    intro eq
    have v := congrArg Fin.val eq
    change (bank (fan i)).val = T+273+j.val at v
    omega
  have regs (i : Fin 142081) : [full (i.castAdd 2),tmp,buf].Nodup := by
    have ne : tmp ≠ buf := (Fin.natAddEmb (T+273)).injective.ne (pad.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      apart _ (pad 0),apart _ (pad 1),ne,not_false_eq_true,and_self,tmp,buf]
  let owners := List.finRange 142081
  let compact := owners.foldr (fun i tail => (compactOwner (full (i.castAdd 2)) tmp buf).seq tail)
    (.act .done : Pr P ((T+273)+LeafCore.small) Q prime U)
  refine ⟨rate,pack.seq compact,?_⟩
  intro w B K W V positive data u S headers live free stock
  obtain ⟨v,D,n,x,user,exec,bill,out,trace,keep,empty⟩ := run w B K positive data u S headers live free
  let price := rate*((V : ℝ)*((max 1 w : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)
  have paid : CleanupBound S D n ⌈price⌉₊ := by
    intro js nd
    have h := bill js nd
    have ceiling := Nat.le_ceil price
    change (n : ℝ)+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+price at h
    have bound : (n : ℝ)+tapeCharge cleanupWeight js D ≤ (tapeCharge cleanupWeight js S : ℝ)+(⌈price⌉₊ : ℝ) :=
      h.trans (add_le_add_right ceiling _)
    exact_mod_cast bound
  obtain ⟨z,F,m,finish,same,total,ready,packed,frame⟩ := compactReturnedOwners outer full tmp buf regs owners
    (List.nodup_finRange _) x v S D n _ (2*V+4) paid out (fun i _ => stock i)
    (empty (pad 0)).1 (empty (pad 0)).2 (empty (pad 1)).2
  refine ⟨z,F,n+m,x,same.trans user,exec.seq finish,by simpa only [owners,List.length_finRange] using total,
    ready,trace,?_,?_,?_⟩
  · intro i
    have h := packed i (List.mem_finRange i)
    simp [h.1,h.2,cleanupWeight,V]
  · intro j off
    have h := frame (scratch j) (fun i _ => scratch.injective.ne (off i).symm)
    exact ⟨h.1.trans (keep j off).1,h.2.trans (keep j off).2⟩
  · intro j
    have h := frame _ (fun i _ => apart _ j)
    exact ⟨h.1.trans (empty j).1,h.2.trans (empty j).2⟩

/-- Execute a compact invocation after its scheduled coordinate change. -/
theorem packedWideCall [M8.Machine.Net] {T Q : ℕ} {P U : Type}
    (n : Fin 9) (p : Fin 32 × Fin 5) (fan : Fin (142081+2) ↪ Fin T)
    (capacity : columnCapacity ≤ Q) (body : P → Pr P T Q prime U) (call : Pr P T Q prime U) :
    let bank := Fin.castAddEmb 273 (n := T)
    let scratch := Fin.castAddEmb LeafCore.small (n := T+273)
    let full := (fan.trans bank).trans scratch
    let owner := bank.trans scratch
    let outer := fun j => embProg owner id (body j)
    ∃ (rate : ℝ) (pack : Pr P ((T+273)+LeafCore.small) Q prime U), ∀ w B K : ℕ,
      let W := B*prime^(64*(w*64))*K
      let V := (prime^w)^16*((prime^w)^112*B*prime^(64*(w*64))*K)
      0 < V → ∀ price (data : Fin 142081 → Fin V → ZMod 2) u S,
      (∀ i j, S.R (scratch (borrowedHeaders T i j)) =
        (Routines.hdr (helperAdjacentView w 1 W i) j).map bitSymbol) →
      HelperFan full data S →
      (∀ j : Fin LeafCore.small, S.L (j.natAdd (T+273)) = [] ∧ S.R (j.natAdd (T+273)) = []) →
      (∀ i : Fin 142081, let j := full (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
      (∀ a v D, HelperFan fan a D →
        (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (D.L j) (D.R j) ≤ 2*V+4) →
        (∀ j, (∀ i, fan i ≠ j) → D.L j = S.L (owner j) ∧ D.R j = S.R (owner j)) →
        ∃ z F m y, Exec body call (mk v D) m (mk z F) ∧ z.user = v.user ∧ CleanupBound D F m price ∧
          HelperFan fan y F ∧ (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
          (∀ j, (∀ i, fan i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j) ∧ BorrowedStep n w ((prime^w)^112*B) K p a y) →
      ∃ z F m y, Exec outer pack (mk u S) m (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F m ((⌈rate*((V : ℝ)*((max 1 w : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
          142081*(2*V+4+14*V+19)+1)+price) ∧ HelperFan full y F ∧ borrowedPackedStep n w B K p data y ∧
        (∀ i : Fin 142081, let j := full (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
        ∀ j, (∀ i, full i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro bank scratch full owner outer
  obtain ⟨rate,pack,run⟩ := compactWideChanges (scheduledSlotChanges n p ((stageRuns.take (stageRuns.idxOf p)).foldl (fun c r => helperChartsAfter n r c) (fun _ => none))) fan capacity outer
  refine ⟨rate,pack.seq (embProg owner id call),?_⟩
  intro w B K W V pos price data u S headers live free stock invoke
  obtain ⟨v,D,k,a,user,start,paid,rep,trace,compact,kept,blank⟩ := run w B K pos data u S headers live free stock
  have before j (away : ∀ i, full i ≠ j) : D.L j = S.L j ∧ D.R j = S.R j := by
    revert away
    refine Fin.addCases (fun l off => kept l (fun i eq => off (i.castAdd 2) (congrArg scratch eq.symm))) (fun l _ => ?_) j
    exact ⟨(blank l).1.trans (free l).1.symm,(blank l).2.trans (free l).2.symm⟩
  obtain ⟨q,G,t,y,exec,same,bill,out,bounded,frame,act⟩ := invoke a (embDn owner v) (embStk owner D)
    rep (fun i => (compact i).le) (fun j off => before (owner j) (fun i => owner.injective.ne (off i)))
  obtain ⟨z,F,placed,_,last,view,exterior⟩ := exec_emb (ι := id) (body' := outer) owner.injective
    (fun _ => rfl) exec v rfl D rfl
  rw [← view] at bill out bounded frame
  refine ⟨z,F,_,y,start.seq placed,last.trans (same.trans user),paid.seq (CleanupBound.place owner exterior bill),
    out,⟨a,trace,act⟩,bounded,?_⟩
  intro j away
  have h : F.L j = D.L j ∧ F.R j = D.R j := by
    by_cases hit : ∃ l, owner l = j
    · obtain ⟨l,rfl⟩ := hit
      exact frame l (fun i eq => away i (congrArg owner eq))
    · exact exterior j (fun l eq => hit ⟨l,eq⟩)
  exact ⟨h.1.trans (before j away).1,h.2.trans (before j away).2⟩

/-- Traverse the stage with the scheduled packing before every borrowed invocation. -/
theorem packedWideSweep [M8.Machine.Net] {T Q : ℕ} {P U : Type}
    (n : Fin 9) (fan : Fin (142081+2) ↪ Fin T)
    (capacity : columnCapacity ≤ Q) (body : P → Pr P T Q prime U) (call : StageRun → Pr P T Q prime U) :
    let bank := Fin.castAddEmb 273 (n := T)
    let scratch := Fin.castAddEmb LeafCore.small (n := T+273)
    let full := (fan.trans bank).trans scratch
    let owner := bank.trans scratch
    let outer := fun j => embProg owner id (body j)
    ∃ (rate : StageRun → ℝ) (pack : Pr P ((T+273)+LeafCore.small) Q prime U), ∀ w B K : ℕ,
      let W := B*prime^(64*(w*64))*K
      let V := (prime^w)^16*((prime^w)^112*B*prime^(64*(w*64))*K)
      0 < V → ∀ (price : StageRun → ℕ) (data : Fin 142081 → Fin V → ZMod 2) u S,
      (∀ i j, S.R (scratch (borrowedHeaders T i j)) =
        (Routines.hdr (helperAdjacentView w 1 W i) j).map bitSymbol) →
      HelperFan full data S →
      (∀ j : Fin LeafCore.small, S.L (j.natAdd (T+273)) = [] ∧ S.R (j.natAdd (T+273)) = []) →
      (∀ i : Fin 142081, let j := full (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
      (∀ p a v D, HelperFan fan a D →
        (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (D.L j) (D.R j) ≤ 2*V+4) →
        (∀ j, (∀ i, fan i ≠ j) → D.L j = S.L (owner j) ∧ D.R j = S.R (owner j)) →
        ∃ z F m y, Exec body (call p) (mk v D) m (mk z F) ∧ z.user = v.user ∧ CleanupBound D F m (price p) ∧
          HelperFan fan y F ∧ (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
          (∀ j, (∀ i, fan i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j) ∧ BorrowedStep n w ((prime^w)^112*B) K p a y) →
      ∃ z F m y, Exec outer pack (mk u S) m (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F m ((stageRuns.map (fun p => (⌈rate p*((V : ℝ)*((max 1 w : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
          142081*(2*V+4+14*V+19)+1)+price p)).sum+1) ∧ HelperFan full y F ∧ stageRuns.foldr (fun p tail a => ∃ b, borrowedPackedStep n w B K p a b ∧ tail b) (· = y) data ∧
        (∀ i : Fin 142081, let j := full (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
        ∀ j, (∀ i, full i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro bank scratch full owner outer
  classical
  choose rate code run using fun p => packedWideCall n p fan capacity body (call p)
  let fold := fun xs : List StageRun => xs.foldr (fun p tail => (code p).seq tail) (.act .done)
  refine ⟨rate,fold stageRuns,?_⟩
  intro w B K W V pos price data u S headers live free stock invoke
  let cost := fun p => (⌈rate p*((V : ℝ)*((max 1 w : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
    142081*(2*V+4+14*V+19)+1)+price p
  let saved := fun (D F : Stacks ((T+273)+LeafCore.small) prime) =>
    ∀ j, (∀ i, full i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j
  have freshHeader i j h : full h ≠ scratch (borrowedHeaders T i j) := by
    exact scratch.injective.ne (borrowedHeaders_apart i j (fan h)).symm
  have freshScratch (j : Fin LeafCore.small) h : full h ≠ j.natAdd (T+273) := by
    intro eq
    have v := congrArg Fin.val eq
    change (bank (fan h)).val = T+273+j.val at v
    omega
  let bounded := fun (D : Stacks ((T+273)+LeafCore.small) prime) =>
    ∀ i : Fin 142081, let j := full (i.castAdd 2); cleanupWeight (D.L j) (D.R j) ≤ 2*V+4
  have sweep (xs : List StageRun) a v D (rep : HelperFan full a D) (small : bounded D) (keep : saved S D) :
      ∃ z F m y, Exec outer (fold xs) (mk v D) m (mk z F) ∧ z.user = v.user ∧
        CleanupBound D F m ((xs.map cost).sum+1) ∧ HelperFan full y F ∧
        xs.foldr (fun p tail a => ∃ b, borrowedPackedStep n w B K p a b ∧ tail b) (· = y) a ∧ bounded F ∧ saved D F := by
    induction xs generalizing a v D with
    | nil => exact ⟨v,D,1,a,Exec.act ..,rfl,fun _ _ => by simp [Nat.add_comm],rep,rfl,small,fun _ _ => ⟨rfl,rfl⟩⟩
    | cons p xs ih =>
      obtain ⟨q,G,t,b,start,user,bill,out,step,weight,frame⟩ := run p w B K pos (price p) a v D
        (fun i j => (keep _ (freshHeader i j)).2.trans (headers i j)) rep
        (fun j => ⟨(keep _ (freshScratch j)).1.trans (free j).1,(keep _ (freshScratch j)).2.trans (free j).2⟩)
        small (fun x z E live compact same => invoke p x z E live compact (fun j off => by
          have h := keep (owner j) (fun i => owner.injective.ne (off i))
          exact ⟨(same j off).1.trans h.1,(same j off).2.trans h.2⟩))
      obtain ⟨z,F,m,y,finish,last,paid,done,trace,final,rest⟩ := ih b q G out weight
        (fun j off => ⟨(frame j off).1.trans (keep j off).1,(frame j off).2.trans (keep j off).2⟩)
      change CleanupBound D G t (cost p) at bill
      exact ⟨z,F,_,y,start.seq finish,last.trans user,by simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using bill.seq paid,done,⟨b,step,trace⟩,final,fun j off =>
          ⟨(rest j off).1.trans (frame j off).1,(rest j off).2.trans (frame j off).2⟩⟩
  exact sweep stageRuns data u S live stock (fun _ _ => ⟨rfl,rfl⟩)

end IntegerMultBounds.MathlibTM2.M6.BitNode
