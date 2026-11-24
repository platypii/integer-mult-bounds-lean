module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open Shared50ModularControl (prime)

/-- Route each paid MOVE to its scheduled owner. All invocations share the
same physical scratch bank. A procedure label records the owner so recursive
calls use the same placement as their caller. -/
theorem moveOwnerSequence {P U I : Type} {T Q V : ℕ} (body : P → Pr P T Q prime U)
    (payload : Fin T) (code : Fin nodeChildren5.length → Pr P T Q prime U)
    (stage : Fin 9) (phase : StageRun) (edge : I → MoveIndex) (ops : List I)
    (action : I → (Fin V → ZMod 2) → Fin V → ZMod 2)
    (price : I → ℕ) (stock : ℕ)
    (ready : Stacks T prime → Prop)
    (transfer : ∀ {S F}, (∀ j, j ≠ payload → S.L j = F.L j ∧ S.R j = F.R j) → ready S → ready F) :
    let target := fun i : I => ownerTape stage phase.1 phase.2 (paidRegister (edge i).val)
    let bank := fun j : Fin 142081 => Record.payloadBank j payload
    let host := fun label : Fin 142081 × P => embProg (bank label.1) (Prod.mk label.1) (body label.2)
    let program := fun i => embProg (bank (target i)) (Prod.mk (target i))
      (code (phaseChildPositions.choose (stage,phase,edge i)))
    (∀ i ∈ ops, ∀ x u S, RecordPayload payload (fun _ => blank) 0 x S →
      cleanupWeight (S.L payload) (S.R payload) ≤ stock →
      ready S →
      ∃ z F n, Exec body (code (phaseChildPositions.choose (stage,phase,edge i))) (mk u S) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound S F n (price i) ∧
        RecordPayload payload (fun _ => blank) 0 (action i x) F ∧
        cleanupWeight (F.L payload) (F.R payload) ≤ stock ∧
        ready F) →
    ∀ (data : Fin 142081 → Fin V → ZMod 2) u S,
      (∀ j, RecordPayload (j.castAdd T) (fun _ => blank) 0 (data j) S) →
      (∀ j : Fin 142081, cleanupWeight (S.L (j.castAdd T)) (S.R (j.castAdd T)) ≤ stock) →
      ready (embStk (Fin.natAddEmb 142081) S) →
      let result := ops.foldl (fun x i => Function.update x (target i) (action i (x (target i)))) data
      ∃ z F n, Exec host (ops.foldr (fun i tail => (program i).seq tail) (.act .done)) (mk u S) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound S F n ((ops.map price).sum+1) ∧
        (∀ j, RecordPayload (j.castAdd T) (fun _ => blank) 0 (result j) F) ∧
        (∀ j : Fin 142081, cleanupWeight (F.L (j.castAdd T)) (F.R (j.castAdd T)) ≤ stock) ∧
        ready (embStk (Fin.natAddEmb 142081) F) := by
  intro target bank host program
  induction ops with
  | nil =>
    intro _ data u S words sizes scratch result
    refine ⟨u,S,1,Exec.act _ _,rfl,?_,words,sizes,scratch⟩
    intro js _
    simp [Nat.add_comm]
  | cons i ops ih =>
    intro worker data u S words sizes scratch result
    let dst := target i
    let place := bank dst
    have port : place payload = dst.castAdd T := Record.payloadBank_shared ..
    have priv j (h : j ≠ payload) : place j = j.natAdd 142081 := Record.payloadBank_private _ _ _ h
    have word : RecordPayload payload (fun _ => blank) 0 (data dst) (embStk place S) := by
      intro k
      simpa only [embStk,Function.comp_apply,port] using words dst k
    obtain ⟨a,D,m,run,user,cost,out,size,clean⟩ := worker i (by simp) (data dst) (embDn place u) (embStk place S)
      word (by simpa only [embStk,Function.comp_apply,port] using sizes dst)
      (transfer (fun j h => by simp [embStk,priv j h]) scratch)
    obtain ⟨v,E,exec,_,same,view,frame⟩ := exec_emb (body' := host) (ι := Prod.mk dst) place.injective
      (fun _ => rfl) run u rfl S rfl
    subst D
    have paid := CleanupBound.place place frame cost
    have away j (h : j ≠ dst) : E.L (j.castAdd T) = S.L (j.castAdd T) ∧ E.R (j.castAdd T) = S.R (j.castAdd T) := by
      apply frame
      intro k
      by_cases eq : k = payload
      · subst k
        rw [port]
        exact (Fin.castAddEmb T).injective.ne h.symm
      · rw [priv k eq]
        intro bad
        have val := congrArg Fin.val bad
        change 142081+k.val = j.val at val
        omega
    let next := Function.update data dst (action i (data dst))
    have nextWords j : RecordPayload (j.castAdd T) (fun _ => blank) 0 (next j) E := by
      by_cases h : j = dst
      · subst j
        intro k
        simpa only [embStk,Function.comp_apply,port,next,Function.update_self] using out k
      · intro k
        simpa only [next,Function.update_of_ne h,(away j h).1,(away j h).2] using words j k
    have nextSizes (j : Fin 142081) : cleanupWeight (E.L (j.castAdd T)) (E.R (j.castAdd T)) ≤ stock := by
      by_cases h : j = dst
      · subst j
        simpa only [embStk,Function.comp_apply,port] using size
      · simpa only [(away j h).1,(away j h).2] using sizes j
    obtain ⟨z,F,n,tail,zu,bill,done⟩ := ih (fun j hj => worker j (List.mem_cons_of_mem _ hj))
      next v E nextWords nextSizes (transfer (fun j h => by simp [embStk,priv j h]) clean)
    refine ⟨z,F,_,exec.seq tail,zu.trans (same.trans user),?_,done⟩
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using paid.seq bill

end IntegerMultBounds.MathlibTM2.M6.BitNode
