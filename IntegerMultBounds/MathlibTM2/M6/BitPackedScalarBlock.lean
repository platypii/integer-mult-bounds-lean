module

public import IntegerMultBounds.MathlibTM2.M6.BitRankScalarPhase
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback Certificates.PR589
open Shared50ModularControl (prime)

/-- A scalar block between scheduled MOVEs returns compact owner words.
Compaction uses the scalar block's cleanup credit and two reusable tapes. -/
theorem packedScalarBlock {k : ℕ} (layout : Fin 661 ↪ Fin k) :
    ∃ states, ∀ {Q T : ℕ} {P U : Type}, states ≤ Q →
    ∀ (fan : Fin (k+2) ↪ Fin T) (body : P → Pr P T Q prime U) (tmp buf : Fin T),
    (∀ j, fan j ≠ tmp) → (∀ j, fan j ≠ buf) → tmp ≠ buf →
    ∀ gs : List RawGate, (∀ g ∈ gs, g ∈ program) →
    ∃ (code : Pr P T Q prime U) (rate : ℕ), ∀ {V : ℕ}, 0 < V →
    let port := fun i : Fin k => fan (i.castAdd 2)
    let bits := fun f : Fin V → ZMod 2 => List.ofFn (fun j => SparseRoleCircuit.encode (a := prime) (f j))
    ∀ (x : Fin k → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ i, S.L (port i) = [] ∧ S.R (port i) = bits (x i)) →
    S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
    let y := gs.foldl (scalarOwnerEffect layout) x
    ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (rate*V) ∧ HelperFan fan y F ∧
      (∀ i, F.L (port i) = [] ∧ F.R (port i) = bits (y i)) ∧
      ∀ j, (∀ i, fan i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨states,compile⟩ := scalarFanBlock layout
  refine ⟨states,?_⟩
  intro Q T P U enough fan body tmp buf tmpApart bufApart sep gs ok
  obtain ⟨gate,rate,run⟩ := compile enough fan body gs ok
  have regs (i : Fin k) : [fan (i.castAdd 2),tmp,buf].Nodup := by simp [tmpApart,bufApart,sep]
  let pack := (List.finRange k).foldr (fun i tail => (compactOwner (fan (i.castAdd 2)) tmp buf).seq tail)
    (.act .done : Pr P T Q prime U)
  refine ⟨gate.seq pack,rate+k*39+1,?_⟩
  intro V positive port bits x u S represented packed tl tr br y
  obtain ⟨a,D,m,exec,cost,user,out,frame⟩ := run positive x u S represented
  obtain ⟨z,F,n,finish,same,paid,live,words,off⟩ := compactReturnedOwners body fan tmp buf regs
    (List.finRange k) (List.nodup_finRange _) y a S D m (rate*V) (2*V+4) cost out
    (fun i _ => by change cleanupWeight (S.L (port i)) (S.R (port i)) ≤ _; simp [cleanupWeight,(packed i).1,(packed i).2,bits])
    ((frame tmp tmpApart).1.trans tl) ((frame tmp tmpApart).2.trans tr) ((frame buf bufApart).2.trans br)
  refine ⟨z,F,m+n,exec.seq finish,same.trans user,?_,live,fun i => words i (List.mem_finRange i),?_⟩
  · intro js nd
    apply (paid js nd).trans
    apply Nat.add_le_add_left
    simp only [List.length_finRange,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    have h : 2*V+4+14*V+19 ≤ 39*V := by omega
    have scale := Nat.mul_le_mul_left k h
    omega
  · intro j outside
    have keep := off j (fun i _ => outside _)
    exact ⟨keep.1.trans (frame j outside).1,keep.2.trans (frame j outside).2⟩

/-- Interleave the phase's scalar prefixes with paid MOVEs and execute the
remaining scalar suffix. The read relation can retain spectator coordinates. -/
theorem packedScalarPhase {k : ℕ} (layout : Fin 661 ↪ Fin k) (afterCopy : Bool) :
    let schedule := selectedPhaseSchedule afterCopy
    let I := Fin schedule.1.length
    ∃ states, ∀ {Q T : ℕ} {P U : Type}, states ≤ Q →
    ∀ (fan : Fin (k+2) ↪ Fin T) (body : P → Pr P T Q prime U) (tmp buf : Fin T),
    (∀ j, fan j ≠ tmp) → (∀ j, fan j ≠ buf) → tmp ≠ buf →
    ∀ move : I → Pr P T Q prime U, ∃ code rate, ∀ {V : ℕ}, 0 < V →
    let X := Fin k → Fin V → ZMod 2
    let target := fun j : I => layout (paidRegister (selectedPhaseIndex afterCopy j).val)
    let packed := fun (x : X) (S : Stacks T prime) => HelperFan fan x S ∧
      ∀ i : Fin k, S.L (fan (i.castAdd 2)) = [] ∧ S.R (fan (i.castAdd 2)) =
        List.ofFn (fun l => SparseRoleCircuit.encode (x i l))
    ∀ (price : I → ℕ) (effect : I → (Fin V → ZMod 2) → (Fin V → ZMod 2) → Prop)
      (seed : Stacks T prime), seed.L tmp = [] → seed.R tmp = [] → seed.R buf = [] →
    (∀ j x u S, packed x S → PrivateTapes fan seed S →
      ∃ word z F n, Exec body (move j) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price j) ∧ effect j (x (target j)) word ∧
        packed (Function.update x (target j) word) F ∧ PrivateTapes fan seed F) →
    ∀ x u S, packed x S → PrivateTapes fan seed S →
      ∃ y z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*V+((List.finRange _).map price).sum) ∧ packed y F ∧ PrivateTapes fan seed F ∧
        (List.finRange _).foldr (fun (j : I) tail (a : X) =>
          let b := schedule.1[j.val].1.foldl (scalarOwnerEffect layout) a
          ∃ word, effect j (b (target j)) word ∧ tail (Function.update b (target j) word))
          (fun a => schedule.2.foldl (scalarOwnerEffect layout) a = y) x := by
  intro schedule I
  obtain ⟨states,build⟩ := packedScalarBlock layout
  refine ⟨states,?_⟩
  intro Q T P U cap fan body tmp buf outsideTmp outsideBuf sep move
  have suffixOK : ∀ g ∈ schedule.2, g ∈ program := by
    have pos : 0 < schedule.1.length := by simpa only [schedule,selectedPhaseSchedule] using selectedPhase_hasMove afterCopy
    let j : I := ⟨schedule.1.length-1,by omega⟩
    have final : j.val+1 = schedule.1.length := by change schedule.1.length-1+1 = _; omega
    simpa only [final,schedule,if_true] using (selectedPhaseGates afterCopy j).2
  obtain ⟨last,lastRate,finish⟩ := build cap fan body tmp buf outsideTmp outsideBuf sep schedule.2 suffixOK
  choose gates coeff run using fun j : I => build cap fan body tmp buf outsideTmp outsideBuf sep
    schedule.1[j.val].1 (selectedPhaseGates afterCopy j).1
  generalize List.finRange schedule.1.length = ops
  induction ops with
  | nil =>
    refine ⟨last,lastRate,?_⟩
    intro V pos X target packed price effect seed tl tr br _ x u S live clean
    obtain ⟨z,F,n,exec,user,cost,out,words,off⟩ := finish pos x u S live.1 live.2
      ((clean _ outsideTmp).1.trans tl) ((clean _ outsideTmp).2.trans tr) ((clean _ outsideBuf).2.trans br)
    exact ⟨_,z,F,n,exec,user,by simpa using cost,⟨out,words⟩,fun l h =>
      ⟨(off l h).1.trans (clean l h).1,(off l h).2.trans (clean l h).2⟩,rfl⟩
  | cons j ops ih =>
    obtain ⟨tail,r,rest⟩ := ih
    refine ⟨((gates j).seq (move j)).seq tail,coeff j+r,?_⟩
    intro V pos X target packed price effect seed tl tr br invoke x u S live clean
    obtain ⟨a,D,n,exec,user,cost,out,words,off⟩ := run j pos x u S live.1 live.2
      ((clean _ outsideTmp).1.trans tl) ((clean _ outsideTmp).2.trans tr) ((clean _ outsideBuf).2.trans br)
    obtain ⟨word,b,E,m,call,same,bill,action,moved,ready⟩ := invoke j _ a D ⟨out,words⟩
      (fun l h => ⟨(off l h).1.trans (clean l h).1,(off l h).2.trans (clean l h).2⟩)
    obtain ⟨y,z,F,t,endRun,state,paid,result,saved,trace⟩ :=
      rest pos price effect seed tl tr br invoke _ b E moved ready
    refine ⟨y,z,F,_,(exec.seq call).seq endRun,state.trans (same.trans user),?_,result,saved,word,action,trace⟩
    simpa only [Nat.add_mul,List.map_cons,List.sum_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      using (cost.seq bill).seq paid

end IntegerMultBounds.MathlibTM2.M6.BitNode
