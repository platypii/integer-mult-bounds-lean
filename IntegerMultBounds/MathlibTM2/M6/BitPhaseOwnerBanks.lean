module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseWorkspace

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open Shared50ModularControl (prime)

/-- Place a family of workers on their respective owner tapes. Two workers
can target the same owner while keeping all their private headers distinct. -/
theorem phaseOwnerBanks {I : Type} [Fintype I] {k : ℕ} (t : I → ℕ)
    (src : (i : I) → Fin (t i)) (target : I → Fin k) :
    ∃ (H : ℕ) (fan : Fin k ↪ Fin H) (bank : (i : I) → Fin (t i) ↪ Fin H),
      (∀ i, bank i (src i) = fan (target i)) ∧
      (∀ i l, l ≠ src i → ∀ j, fan j ≠ bank i l) ∧
      ∀ (X : Stacks k prime) (seed : (i : I) → Stacks (t i) prime),
        ∃ S : Stacks H prime, embStk fan S = X ∧ ∀ i l, l ≠ src i →
          S.L (bank i l) = (seed i).L l ∧ S.R (bank i l) = (seed i).R l := by
  let front := fun i : I => Fin.castAddEmb (t i) (n := k)
  let place := fun i => Record.payloadBank (target i) (src i)
  obtain ⟨H,fan,windows,shared,_,prepare,apart⟩ := copyWindowBanks (fun i => k+t i) front
  have privateSlot i (l : Fin (t i)) (ne : l ≠ src i) (j : Fin k) : front i j ≠ place i l := by
    rw [show place i l = l.natAdd k from Record.payloadBank_private _ _ _ ne]
    intro eq
    have bad := congrArg Fin.val eq
    simp only [front,Fin.castAddEmb_apply,Fin.val_castAdd,Fin.val_natAdd] at bad
    omega
  refine ⟨H,fan,fun i => (place i).trans (windows i),?_,?_,?_⟩
  · intro i
    exact (congrArg (windows i) (Record.payloadBank_shared ..)).trans (shared i (target i))
  · intro i l ne
    exact (apart i _ (privateSlot i l ne)).1
  · intro X seed
    let initial (i : I) : Stacks (k+t i) prime := ⟨X.inp,X.out,
      Fin.append X.L (seed i).L,Fin.append X.R (seed i).R⟩
    obtain ⟨S,view,priv⟩ := prepare X initial
    refine ⟨S,view,?_⟩
    intro i l ne
    have h := priv i _ (privateSlot i l ne)
    simpa only [Function.Embedding.trans_apply,place,Record.payloadBank_private _ _ _ ne,initial,Fin.append_right] using h

/-- Execute the ordered MOVE list on packed owner words. Each call restores
its private tapes, so repeated targets and repeated workers are allowed. -/
theorem phaseOwnerSequence {I P U : Type} {H k Q V : ℕ} (t : I → ℕ)
    (src : (i : I) → Fin (t i)) (target : I → Fin k) (fan : Fin k ↪ Fin H)
    (bank : (i : I) → Fin (t i) ↪ Fin H) (shared : ∀ i, bank i (src i) = fan (target i))
    (apart : ∀ i l, l ≠ src i → ∀ j, fan j ≠ bank i l)
    (table : (i : I) → P → Pr P (t i) Q prime U) (code : (i : I) → Pr P (t i) Q prime U)
    (seed : (i : I) → Stacks (t i) prime) (empty : ∀ i, (seed i).L (src i) = [])
    (price : I → ℕ) (effect : I → (Fin V → ZMod 2) → (Fin V → ZMod 2) → Prop) :
    let bits := fun x : Fin V → ZMod 2 => List.ofFn (fun j => SparseRoleCircuit.encode (a := prime) (x j))
    let host := fun p : I × P => embProg (bank p.1) (Prod.mk p.1) (table p.1 p.2)
    let placed := fun i => embProg (bank i) (Prod.mk i) (code i)
    let rep := fun (x : Fin k → Fin V → ZMod 2) (S : Stacks H prime) =>
      (∀ j, S.L (fan j) = [] ∧ S.R (fan j) = bits (x j)) ∧
      ∀ i l, l ≠ src i → S.L (bank i l) = (seed i).L l ∧ S.R (bank i l) = (seed i).R l
    (∀ i x u (D : Stacks (t i) prime), D.L = (seed i).L → D.R = Function.update (seed i).R (src i) (bits x) →
      ∃ y z F n, effect i x y ∧ Exec (table i) (code i) (mk u D) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound D F n (price i) ∧ F.L = D.L ∧ F.R = Function.update D.R (src i) (bits y)) →
    ∀ (ops : List I) x u S, rep x S →
      ∃ y z F n, Exec host (ops.foldr (fun i tail => (placed i).seq tail) (.act .done)) (mk u S) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound S F n ((ops.map price).sum+1) ∧ rep y F ∧
        ops.foldr (fun i tail a => ∃ word, effect i (a (target i)) word ∧ tail (Function.update a (target i) word))
          (fun a => a = y) x := by
  classical
  intro bits host placed rep worker ops
  induction ops with
  | nil =>
    intro x u S ready
    exact ⟨x,u,S,1,Exec.act _ _,rfl,(fun js _ => by simp [Nat.add_comm]),ready,rfl⟩
  | cons i ops ih =>
    intro x u S ready
    let D := embStk (bank i) S
    have left : D.L = (seed i).L := by
      funext l
      by_cases eq : l = src i
      · subst l; simpa [D,embStk,shared,empty] using (ready.1 (target i)).1
      · exact (ready.2 i l eq).1
    have right : D.R = Function.update (seed i).R (src i) (bits (x (target i))) := by
      funext l
      by_cases eq : l = src i
      · subst l; simpa [D,embStk,shared] using (ready.1 (target i)).2
      · rw [Function.update_of_ne eq]; exact (ready.2 i l eq).2
    obtain ⟨word,a,B,m,action,exec,user,cost,fl,fr⟩ := worker i _ (embDn (bank i) u) D left right
    obtain ⟨b,E,placedRun,_,same,view,off⟩ := exec_emb (body' := host) (ι := Prod.mk i)
      (bank i).injective (fun _ => rfl) exec u rfl S rfl
    subst B
    have keep (l : Fin H) (ne : l ≠ fan (target i)) : E.L l = S.L l ∧ E.R l = S.R l := by
      by_cases hit : ∃ j, bank i j = l
      · obtain ⟨j,rfl⟩ := hit
        have diff : j ≠ src i := fun eq => ne (eq ▸ shared i)
        exact ⟨congrFun fl j,(congrFun fr j).trans (Function.update_of_ne diff ..)⟩
      · exact off l (not_exists.mp hit)
    have next : rep (Function.update x (target i) word) E := by
      constructor
      · intro j
        by_cases eq : j = target i
        · subst j
          rw [← shared i,Function.update_self]
          exact ⟨(congrFun fl _).trans ((congrFun left _).trans (empty i)),
            (congrFun fr _).trans (Function.update_self ..)⟩
        · rw [Function.update_of_ne eq]
          exact ⟨(keep _ (fan.injective.ne eq)).1.trans (ready.1 j).1,
            (keep _ (fan.injective.ne eq)).2.trans (ready.1 j).2⟩
      · intro j l ne
        have saved := keep _ (apart j l ne (target i)).symm
        exact ⟨saved.1.trans (ready.2 j l ne).1,saved.2.trans (ready.2 j l ne).2⟩
    obtain ⟨y,z,F,n,rest,state,bill,done,trace⟩ := ih _ b E next
    refine ⟨y,z,F,m+n,placedRun.seq rest,state.trans (same.trans user),?_,done,word,action,trace⟩
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using (cost.place (bank i) off).seq bill

end IntegerMultBounds.MathlibTM2.M6.BitNode
