module

public import IntegerMultBounds.MathlibTM2.M6.BitInitializedSweepChart
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^(w+1)) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Run both sweep charts around the embedded worker. A single preparation
supplies the record for both directions; the middle call cannot alter it. -/
theorem compactFlatChartWorker [M8.Machine.Net] (n : Fin 9) :
    ∃ entrySpace returnSpace states : ℕ, ∀ {P U : Type} {t T Q : ℕ}
      (body : P → Pr P t Q prime U) (worker : Pr P t Q prime U)
      (place : Fin t ↪ Fin T) (localFan : Fin (142081+2) ↪ Fin t)
      (entry : Fin (rowSwapBlock.tapes+35+entrySpace) ↪ Fin T)
      (ret : Fin returnSpace ↪ Fin T) (caller : Fin 6 ↪ Fin T),
      let host := fun f => embProg place id (body f)
      let fan := localFan.trans place
      states ≤ Q → (∀ i j, entry i ≠ place j) → (∀ i j, ret i ≠ place j) →
      (∀ i j, ret i ≠ entry j) → (∀ i j, caller i ≠ place j) →
      (∀ i j, entry i ≠ caller j) → (∀ i j, ret i ≠ caller j) →
      ∃ (A B : ℝ) (code : Pr P T Q prime U), ∀ w W, 0 < W →
        let M := prime^(w+1)
        ∀ {V : ℕ} (size : M^128*W = V),
        ∀ (price : ℕ) (initial : Stacks t prime) {c : ℕ} (control : Fin c → Fin t),
        (∀ i j, localFan i ≠ control j) →
        (∀ (x : Fin 142081 → Fin V → ZMod 2) u D, HelperFan localFan x D →
          (∀ i : Fin 142081, let j := localFan (i.castAdd 2); cleanupWeight (D.L j) (D.R j) ≤ 2*V+4) →
          (∀ j, (∀ i, localFan i ≠ j) → D.L j = initial.L j ∧ D.R j = initial.R j) →
          ∃ z F k y, Exec body worker (mk u D) k (mk z F) ∧ CleanupBound D F k price ∧
            z.user = u.user ∧ HelperFan localFan y F ∧
            (∀ i : Fin 142081, let j := localFan (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
            (∀ j, F.L (control j) = D.L (control j) ∧ F.R (control j) = D.R (control j)) ∧ ∀ j : Fin W,
            sweepRoles n 0 j (sweepView (w := w+1) size y) =
              (Piece.stage n).run (sweepRoles n 0 j (sweepView (w := w+1) size x))) →
        ∀ (x : Fin 142081 → Fin (M^128*W) → ZMod 2) u S, HelperFan fan x S →
          (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*(M^128*W)+4) →
          (∀ j, (∀ i, localFan i ≠ j) → S.L (place j) = initial.L j ∧ S.R (place j) = initial.R j) →
          S.R (caller 0) = binSyms M.size M → S.R (caller 1) = binSyms W.size W →
          S.R (caller 2) = binSyms 1 1 → S.R (caller 3) = binSyms (w+1).size (w+1) →
          S.L (caller 4) = [] → S.R (caller 4) = [] → S.R (caller 5) = [] →
          (∀ i, S.L (entry i) = [] ∧ S.R (entry i) = []) →
          (∀ i, S.L (ret i) = [] ∧ S.R (ret i) = []) →
          ∃ z F k y, Exec host code (mk u S) k (mk z F) ∧ z.user = u.user ∧
            CleanupBound S F k (⌈A*((M^128*W : ℕ) : ℝ)*((w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+price+
              ⌈B*((M^128*W : ℕ) : ℝ)*((w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau⌉₊+2*(142081*(2*(M^128*W)+4+14*(M^128*W)+19)+1)) ∧
            HelperFan fan y F ∧
            (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*(M^128*W)+4) ∧
            (∀ j, F.L (place (control j)) = S.L (place (control j)) ∧ F.R (place (control j)) = S.R (place (control j))) ∧
            (∀ j, (∀ i, place i ≠ j) → (∀ i, entry i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) ∧ ∀ j : Fin W,
              let address := fun z => flatWindowEquiv (w+1) W (windowState (w+1) z,j)
              readRoles address y = (Piece.stage n).run (readRoles address x) := by
  obtain ⟨a,qa,setup⟩ := prepareSweepFan n false
  obtain ⟨b,qb,restore⟩ := initializedSweepFan n true
  refine ⟨a,b,max qa qb,?_⟩
  intro P U t T Q body worker place localFan entry ret caller host fan capacity entryOff retOff disjoint callerOff sourceA sourceB
  let owners := sweepRoleTape.trans ((Fin.castAddEmb 2).trans fan)
  let recBank := (Fin.castAddEmb a).trans entry
  obtain ⟨A,load,enter⟩ := setup host entry caller fan ((le_max_left _ _).trans capacity)
    (fun _ _ => entryOff _ _) sourceA (fun _ => (callerOff _ _).symm)
  obtain ⟨B,unload,leave⟩ := restore host ret recBank fan (caller 3) ((le_max_right _ _).trans capacity)
    (fun _ _ => disjoint _ _) (fun _ _ => retOff _ _) (fun _ _ => entryOff _ _) (fun _ => sourceB _ _)
    (fun _ => (callerOff _ _).symm)
  let ids := List.finRange 142081
  let port := fun i : Fin 142081 => fan (i.castAdd 2)
  let compact := ids.foldr (fun i tail => (compactOwner (port i) (caller 4) (caller 5)).seq tail)
    (.act .done : Pr P T Q prime U)
  have regs i : [port i,caller 4,caller 5].Nodup := by
    have off j : port i ≠ caller j := (callerOff j _).symm
    simp [List.nodup_cons,off,caller.injective.ne (by decide : (4 : Fin 6) ≠ 5)]
  have materialize {V} (x : Fin 142081 → Fin V → ZMod 2) u (S D : Stacks T prime) (n : ℕ) (fee : ℝ)
      (bill : ∀ js, js.Nodup → (n : ℝ)+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+fee)
      (live : HelperFan fan x D) (stock : ∀ i, cleanupWeight (S.L (port i)) (S.R (port i)) ≤ 2*V+4)
      (tl : D.L (caller 4) = []) (tr : D.R (caller 4) = []) (br : D.R (caller 5) = []) :
    ∃ z F m, Exec host compact (mk u D) m (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F (n+m) (⌈fee⌉₊+142081*(2*V+4+14*V+19)+1) ∧ HelperFan fan x F ∧
      (∀ i, cleanupWeight (F.L (port i)) (F.R (port i)) ≤ 2*V+4) ∧
      ∀ j, (∀ i, port i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j := by
    have paid : CleanupBound S D n ⌈fee⌉₊ := by
      intro js nd
      have h := (bill js nd).trans (add_le_add_right (Nat.le_ceil fee) _)
      exact_mod_cast h
    obtain ⟨z,F,m,exec,user,total,rep,packed,frame⟩ := compactReturnedOwners host fan _ _ regs ids
      (List.nodup_finRange _) x u S D n _ _ paid live (fun i _ => stock i) tl tr br
    have weight i : cleanupWeight (F.L (port i)) (F.R (port i)) ≤ 2*V+4 := by
      have h := packed i (List.mem_finRange i)
      simp only [port] at *
      rw [h.1,h.2]
      simp [cleanupWeight]
    exact ⟨z,F,m,exec,user,by simpa only [ids,List.length_finRange] using total,rep,weight,fun j h => frame j (fun i _ => h i)⟩
  refine ⟨A,B,((load.seq compact).seq (embProg place id worker)).seq (unload.seq compact),?_⟩
  intro w W pos M V size price initial c control apart execute x u S live compactIn fresh modulus spectators unit prec left tmp saved free vacant
  subst V
  obtain ⟨v,D,i,p,start,user,first,ready,forward,_,record,_,frame⟩ :=
    enter w W pos u S x live modulus spectators unit prec tmp saved free
  have callerFrame h := frame (caller h) (fun _ => (callerOff h _).symm) (fun r => sourceA r h)
  obtain ⟨v',E,i',compactA,uA,paidA,repA,wA,offA⟩ := materialize p v S D i _ first ready compactIn
    ((callerFrame 4).1.trans left) ((callerFrame 4).2.trans tmp) ((callerFrame 5).2.trans saved)
  have quiet j (outside : ∀ i, place i ≠ j) := offA j (fun i => outside _)
  obtain ⟨q,L,j,b,call,paid,same,repB,wB,controlFrame,act⟩ := execute p (embDn place v') (embStk place E) repA wA (by
    intro k outside
    have before := frame (place k) (fun r => place.injective.ne (outside _)) (fun _ => entryOff _ _)
    have after := offA (place k) (fun i => place.injective.ne (outside _))
    exact ⟨after.1.trans (before.1.trans (fresh k outside).1),after.2.trans (before.2.trans (fresh k outside).2)⟩)
  obtain ⟨z,G,middle,_,zu,view,off⟩ := exec_emb (body' := host) (ι := id) place.injective
    (fun _ => rfl) call v' rfl E rfl
  rw [← view] at paid repB wB controlFrame
  have preserved l (outside : ∀ i, place i ≠ l) (apart : ∀ i, entry i ≠ l) :
      G.L l = S.L l ∧ G.R l = S.R l := by
    have f := frame l (fun _ => outside _) apart
    have c := quiet l outside
    have g := off l outside
    exact ⟨g.1.trans (c.1.trans f.1),g.2.trans (c.2.trans f.2)⟩
  have ch l := preserved (caller l) (fun i => (callerOff l i).symm) (fun i => sourceA i l)
  obtain ⟨q',H,k,y,finish,last,final,out,back,_,lastFrame⟩ := leave w W pos z G b (by
    intro i ne
    have apart h := (entryOff (i.castAdd a) h).symm
    have g := off (recBank i) apart
    have c := quiet (recBank i) apart
    exact ⟨g.1.trans (c.1.trans (record i ne).1),g.2.trans (c.2.trans (record i ne).2)⟩) repB
    ((ch 3).2.trans prec) (fun i => by
      have h := preserved (ret i) (fun j => (retOff i j).symm) (fun j => (disjoint i j).symm)
      exact ⟨h.1.trans (vacant i).1,h.2.trans (vacant i).2⟩)
  have endChart l := lastFrame (caller l) (fun _ => (callerOff l _).symm)
  obtain ⟨z',F,k',compactB,uB,paidB,done,weight,offB⟩ := materialize y q' G H k _ final out wB
    ((endChart 4).1.trans ((ch 4).1.trans left)) ((endChart 4).2.trans ((ch 4).2.trans tmp))
    ((endChart 5).2.trans ((ch 5).2.trans saved))
  refine ⟨z',F,_,y,((start.seq compactA).seq middle).seq (finish.seq compactB),
    uB.trans (last.trans (zu.trans (same.trans (uA.trans user)))),?_,done,weight,?_,?_,?_⟩
  · have total := (paidA.seq (CleanupBound.place place off paid)).seq paidB
    have sum (a b c d : ℕ) : a+c+b+2*(d+1) = (a+d+1+c)+(b+d+1) := by omega
    rw [sum]
    exact total
  · intro j
    let l := place (control j)
    have disj i : fan i ≠ l := place.injective.ne (apart i j)
    have a := frame l (fun i => disj _) (fun i => entryOff i _)
    have b := offA l (fun i => disj _)
    have c := controlFrame j
    have d := lastFrame l (fun i => disj _)
    have e := offB l (fun i => disj _)
    exact ⟨e.1.trans (d.1.trans (c.1.trans (b.1.trans a.1))),
      e.2.trans (d.2.trans (c.2.trans (b.2.trans a.2)))⟩
  · intro l outside apart
    have b := offB l (fun i => outside _)
    have h := lastFrame l (fun i => outside _)
    have g := preserved l outside apart
    exact ⟨b.1.trans (h.1.trans g.1),b.2.trans (h.2.trans g.2)⟩
  · intro j address
    have enterRead := sweepRoles_of_flat n x (sweepView (w := w+1) rfl p) (fun r i => forward r i) j
    have leaveRead := sweepRoles_of_flat n y (sweepView (w := w+1) rfl b) (fun r i => (back r i).symm) j
    simpa only [address,flatWindowEquiv_read,Fin.cast_refl,id_eq] using
      leaveRead.symm.trans ((act j).trans (congrArg (Piece.stage n).run enterRead))

end IntegerMultBounds.MathlibTM2.M6.BitNode
