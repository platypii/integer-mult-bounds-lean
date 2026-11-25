module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseWorkspace
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedWorkerSeed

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

/-- Run a local packed MOVE on one shared owner and preserve the scalar controls. -/
theorem placedPhaseOwner {P R U : Type} {H t k Q V : ℕ}
    (fan : Fin (k+2) ↪ Fin H) (bank : Fin t ↪ Fin H) (target : Fin k) (src : Fin t)
    (shared : bank src = fan (target.castAdd 2)) (table : P → Pr P t Q prime U)
    (body : R → Pr R H Q prime U) (label : P → R) (installed : ∀ p, body (label p) = embProg bank label (table p))
    (code : Pr P t Q prime U) (price : ℕ) (effect : (Fin V → ZMod 2) → (Fin V → ZMod 2) → Prop)
    (seed : Stacks t prime) (empty : seed.L src = []) :
    let bits := fun x : Fin V → ZMod 2 => List.ofFn (fun j => SparseRoleCircuit.encode (a := prime) (x j))
    let packed := fun (x : Fin k → Fin V → ZMod 2) (S : Stacks H prime) => HelperFan fan x S ∧
      ∀ i : Fin k, S.L (fan (i.castAdd 2)) = [] ∧ S.R (fan (i.castAdd 2)) = bits (x i)
    (∀ x u (D : Stacks t prime), D.L = seed.L → D.R = Function.update seed.R src (bits x) →
      ∃ y z F n, effect x y ∧ Exec table code (mk u D) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound D F n price ∧ F.L = D.L ∧ F.R = Function.update D.R src (bits y)) →
    ∀ x u S, packed x S → (∀ l, l ≠ src → S.L (bank l) = seed.L l ∧ S.R (bank l) = seed.R l) →
    ∃ word z F n, Exec body (embProg bank label code) (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n price ∧ effect (x target) word ∧ packed (Function.update x target word) F ∧
      ∀ j, j ≠ fan (target.castAdd 2) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro bits packed worker x u S ready privateSeed
  let D := embStk bank S
  have left : D.L = seed.L := by
    funext l
    by_cases eq : l = src
    · subst l; simpa [D,embStk,shared,empty] using (ready.2 target).1
    · exact (privateSeed l eq).1
  have right : D.R = Function.update seed.R src (bits (x target)) := by
    funext l
    by_cases eq : l = src
    · subst l; simpa [D,embStk,shared] using (ready.2 target).2
    · rw [Function.update_of_ne eq]; exact (privateSeed l eq).2
  obtain ⟨word,a,B,m,action,exec,user,cost,fl,fr⟩ := worker _ (embDn bank u) D left right
  obtain ⟨b,E,placed,_,same,view,off⟩ := exec_emb bank.injective installed exec u rfl S rfl
  subst B
  have keep l (ne : l ≠ fan (target.castAdd 2)) : E.L l = S.L l ∧ E.R l = S.R l := by
    by_cases hit : ∃ j, bank j = l
    · obtain ⟨j,rfl⟩ := hit
      exact ⟨congrFun fl j,(congrFun fr j).trans (Function.update_of_ne (fun eq => ne ((congrArg bank eq).trans shared)) ..)⟩
    · exact off l (not_exists.mp hit)
  have exactWord : E.L (fan (target.castAdd 2)) = [] ∧ E.R (fan (target.castAdd 2)) = bits word := by
    rw [← shared]
    exact ⟨(congrFun fl src).trans ((congrFun left src).trans empty),(congrFun fr src).trans (Function.update_self ..)⟩
  refine ⟨word,b,E,m,placed,same.trans user,cost.place bank off,action,⟨?_,?_⟩,keep⟩
  · apply fanUpdate target word ready.1
    · exact recordPayload_of_encodedWord _ _ _ exactWord.1 exactWord.2
    · exact fun j ne => keep _ (fan.injective.ne ne)
  · intro j
    by_cases eq : j = target
    · subst j; simpa using exactWord
    · rw [Function.update_of_ne eq]
      have h := keep _ (fan.injective.ne ((Fin.castAddEmb 2).injective.ne eq))
      exact ⟨h.1.trans (ready.2 j).1,h.2.trans (ready.2 j).2⟩

-- The standalone MOVE-only sequence is available in b77ea8ee.

end IntegerMultBounds.MathlibTM2.M6.BitNode
