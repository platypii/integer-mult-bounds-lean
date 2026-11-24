module

public import IntegerMultBounds.MathlibTM2.M6.BitCopyOwnerFrame

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Restore a compact helper after a COPY window. The two new scratch tapes return
empty, and the next window inherits a helper of weight exactly twice its volume plus four. -/
theorem compactCopyFanout {T Q k V : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (fan : Fin (k+2) ↪ Fin T) (helper : Fin k) :
    let place := Fin.castAddEmb 2 (n := T)
    let host := fun j => embProg place id (body j)
    let src := fan (helper.castAdd 2)
    let tmp := (0 : Fin 2).natAdd T
    let buf := (1 : Fin 2).natAdd T
    let full := fan.trans place
    ∀ (u : HS (T+2) Q prime U) (S : Stacks (T+2) prime) price
      (out : Fin k → Fin V → ZMod 2),
    (∀ j : Fin 2, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
    (∃ z D n, Exec body code (mk (embDn place u) (embStk place S)) n (mk z D) ∧
      z.user = u.user ∧ CleanupBound (embStk place S) D n
        (price+3*cleanupWeight (S.L (place src)) (S.R (place src))) ∧ HelperFan fan out D) →
    ∃ z F n, Exec host ((embProg place id code).seq (compactOwner (place src) tmp buf))
      (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+4*cleanupWeight (S.L (place src)) (S.R (place src))+14*V+19) ∧
      HelperFan full out F ∧ cleanupWeight (F.L (place src)) (F.R (place src)) = 2*V+4 ∧
      ∀ j : Fin 2, F.L (j.natAdd T) = [] ∧ F.R (j.natAdd T) = [] := by
  intro place host src tmp buf full u S price out empty window
  obtain ⟨v,D,n,run,same,paid,live⟩ := window
  obtain ⟨w,E,exec,_,wu,view,frame⟩ := exec_emb (body' := host) (ι := id) place.injective
    (fun _ => rfl) run u rfl S rfl
  subst D
  have apart (i : Fin T) (j : Fin 2) : place i ≠ j.natAdd T := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+j.val at h
    omega
  have scratch j := And.intro ((frame _ (fun i => apart i j)).1.trans (empty j).1)
    ((frame _ (fun i => apart i j)).2.trans (empty j).2)
  have represented : HelperFan full out E := live
  have word : WordAtZero (out helper) (E.L (place src)) (E.R (place src)) := by
    intro j
    rw [← encodedOwnerCell]
    simpa only [sub_zero,full,src,Function.Embedding.trans_apply] using fanPayload represented helper j
  have regs : [place src,tmp,buf].Nodup := by
    simp [List.nodup_cons,tmp,buf,apart,Fin.natAdd_inj]
  obtain ⟨z,user,finish⟩ := compactOwner_exec host (place src) tmp buf regs (out helper) w E word
    (scratch 0).1 (scratch 0).2 (scratch 1).2
  let xs := List.ofFn fun i => SparseRoleCircuit.encode (a := prime) (out helper i)
  let F := {E with L := Function.update E.L (place src) [], R := Function.update E.R (place src) xs}
  have keep j (ne : j ≠ place src) : F.L j = E.L j ∧ F.R j = E.R j := by simp [F,ne]
  have l : F.L (place src) = [] := Function.update_self ..
  have r : F.R (place src) = xs := Function.update_self ..
  refine ⟨z,F,_,exec.seq finish,user.trans (wu.trans same),?_,?_,?_,?_⟩
  · have cost := compactCharge (place src) S E xs (CleanupBound.place place frame paid)
    simpa only [xs,List.length_ofFn,Nat.add_assoc,Nat.succ_mul, Nat.one_mul] using cost
  · have restored := fanUpdate helper (out helper) represented (F := F) (by
      intro j
      change readAt blank (F.L (place src)) (F.R (place src)) _ = _
      rw [l,r,sub_zero,encodedOwnerCell,readAt_nil_left,putWord_blank_zero])
      (fun j ne => keep _ (full.injective.ne ne))
    simpa only [Function.update_eq_self] using restored
  · simp [l,r,xs,cleanupWeight]
  · intro j
    obtain ⟨hl,hr⟩ := keep _ (apart src j).symm
    exact ⟨hl.trans (scratch j).1,hr.trans (scratch j).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
