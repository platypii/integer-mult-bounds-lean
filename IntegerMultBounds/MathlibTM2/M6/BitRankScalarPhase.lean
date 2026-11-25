module

public import IntegerMultBounds.MathlibTM2.M6.BitParentRankCall
public import IntegerMultBounds.MathlibTM2.M6.BitScalarMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Certificates.PR589
open Shared50ModularControl (prime)

/-- Execute a selected scalar block on the permanent owners, preserving the
parent's loaded rank headers and the private recursive workspace. -/
private theorem scalarFanBlock {k : ℕ} (layout : Fin 661 ↪ Fin k) :
    ∃ states, ∀ {Q T : ℕ} {P U : Type}, states ≤ Q →
    ∀ (fan : Fin (k+2) ↪ Fin T) (body : P → Pr P T Q prime U)
      (gs : List RawGate), (∀ g ∈ gs, g ∈ program) →
    ∃ (code : Pr P T Q prime U) (rate : ℕ), ∀ {V : ℕ}, 0 < V →
    ∀ (x : Fin k → Fin V → ZMod 2) u S, HelperFan fan x S →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ CleanupBound S F n (rate*V) ∧
        z.user = u.user ∧ HelperFan fan (gs.foldl (scalarOwnerEffect layout) x) F ∧
        ∀ j, (∀ i, fan i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨states,build⟩ := scalarOwnerLinear layout
  refine ⟨states,?_⟩
  intro Q T P U cap fan body gs allowed
  obtain ⟨code,rate,run⟩ := build (U := U) cap gs allowed
  refine ⟨embProg fan Empty.elim code,rate,?_⟩
  intro V positive x u S rep
  obtain ⟨a,D,n,exec,paid,user,out⟩ := run positive x (embDn fan u) (embStk fan S) rep
  obtain ⟨z,F,placed,_,same,view,off⟩ := exec_emb (body' := body) (ι := Empty.elim) fan.injective
    (fun f => nomatch f) exec u rfl S rfl
  rw [← view] at paid out
  exact ⟨z,F,n,placed,paid.place fan off,same.trans user,out,off⟩

/-- Interleave the concrete PR589 scalar gates with the paid rank moves of
one phase. The final scalar suffix runs exactly once after the last move. -/
theorem rankedScalarPhase {k : ℕ} (layout : Fin 661 ↪ Fin k) (afterCopy : Bool) :
    ∃ states, ∀ {Q T : ℕ} {P U : Type}, states ≤ Q →
    let schedule := selectedPhaseSchedule afterCopy
    let I := Fin schedule.1.length
    ∀ (fan : Fin (k+2) ↪ Fin T) (body : P → Pr P T Q prime U) (move : MoveIndex → Pr P T Q prime U),
    ∃ (code : Pr P T Q prime U) (rate : ℕ), ∀ {V : ℕ}, 0 < V →
    let target := fun i : I => layout (paidRegister (selectedPhaseIndex afterCopy i).val)
    ∀ (action : MoveIndex → (Fin V → ZMod 2) → Fin V → ZMod 2) (price : MoveIndex → ℕ) (seed : Stacks T prime),
    let update := fun (i : I) (x : Fin k → Fin V → ZMod 2) =>
      Function.update x (target i) (action (selectedPhaseIndex afterCopy i) (x (target i)))
    let step := fun x (i : I) => update i (schedule.1[i.val].1.foldl (scalarOwnerEffect layout) x)
    (∀ i x u S, HelperFan fan x S → PrivateTapes fan seed S →
      ∃ z F n, Exec body (move (selectedPhaseIndex afterCopy i)) (mk u S) n (mk z F) ∧ CleanupBound S F n (price (selectedPhaseIndex afterCopy i)) ∧ z.user = u.user ∧
        HelperFan fan (update i x) F ∧ ∀ j, j ≠ fan ((target i).castAdd 2) → F.L j = S.L j ∧ F.R j = S.R j) →
    ∀ x u S, HelperFan fan x S → PrivateTapes fan seed S →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧
        CleanupBound S F n (rate*V+((List.finRange schedule.1.length).map (fun i => price (selectedPhaseIndex afterCopy i))).sum) ∧ z.user = u.user ∧
        HelperFan fan (schedule.2.foldl (scalarOwnerEffect layout) ((List.finRange schedule.1.length).foldl step x)) F ∧
        PrivateTapes fan seed F := by
  obtain ⟨states,build⟩ := scalarFanBlock layout
  refine ⟨states,?_⟩
  intro Q T P U cap schedule I fan body move
  have suffixOK : ∀ g ∈ schedule.2, g ∈ program := by
    have nonempty : 0 < schedule.1.length := by simpa only [schedule,selectedPhaseSchedule] using selectedPhase_hasMove afterCopy
    let j : I := ⟨schedule.1.length-1,by omega⟩
    have final : j.val+1 = (selectedPhaseSchedule afterCopy).1.length := by change schedule.1.length-1+1 = schedule.1.length; omega
    simpa only [if_pos final] using (selectedPhaseGates afterCopy j).2
  obtain ⟨last,lastRate,finish⟩ := build cap fan body schedule.2 suffixOK
  choose gates coeff run using fun i : I => build cap fan body schedule.1[i.val].1 (selectedPhaseGates afterCopy i).1
  generalize List.finRange schedule.1.length = ops
  induction ops with
  | nil =>
    refine ⟨last,lastRate,?_⟩
    intro V pos target action price seed update step _ x u S rep ready
    obtain ⟨z,F,n,exec,paid,user,out,frame⟩ := finish pos x u S rep
    exact ⟨z,F,n,exec,by simpa using paid,user,out,fun j h =>
      ⟨(frame j h).1.trans (ready j h).1,(frame j h).2.trans (ready j h).2⟩⟩
  | cons i ops ih =>
    obtain ⟨tail,r,rest⟩ := ih
    refine ⟨((gates i).seq (move (selectedPhaseIndex afterCopy i))).seq tail,coeff i+r,?_⟩
    intro V pos target action price seed update step invoke x u S rep ready
    obtain ⟨a,D,n,exec,paid,user,out,frame⟩ := run i pos x u S rep
    obtain ⟨b,E,m,call,cost,same,moved,keep⟩ := invoke i _ a D out (fun j h =>
      ⟨(frame j h).1.trans (ready j h).1,(frame j h).2.trans (ready j h).2⟩)
    have privateBank : PrivateTapes fan seed E := by
      intro j off
      have samePort := keep j (off _).symm
      exact ⟨samePort.1.trans ((frame j off).1.trans (ready j off).1),
        samePort.2.trans ((frame j off).2.trans (ready j off).2)⟩
    obtain ⟨z,F,t,endRun,bill,state,result,clean⟩ := rest pos action price seed invoke _ b E moved privateBank
    refine ⟨z,F,_,(exec.seq call).seq endRun,?_,state.trans (same.trans user),result,clean⟩
    have h := (paid.seq cost).seq bill
    simpa only [Nat.add_mul,List.map_cons,List.sum_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end IntegerMultBounds.MathlibTM2.M6.BitNode
