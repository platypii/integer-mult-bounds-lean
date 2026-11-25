module

public import IntegerMultBounds.MathlibTM2.M6.BitBasisRankCall
public import IntegerMultBounds.MathlibTM2.Cover.FallbackLeafFrame

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open Shared50ModularControl (prime)

private def appendBank {m n : ℕ} (S : Stacks m prime) (D : Stacks n prime) : Stacks (m+n) prime :=
  ⟨S.inp,S.out,Fin.append S.L D.L,Fin.append S.R D.R⟩

/-- Both basis passes share the block tape. The rank worker shares the owner
tape. All three keep their own private headers. -/
theorem phaseWorkspace {a b t : ℕ} (src : Fin a) (dst : Fin b) (slot : Fin t) :
    let H := 6+a+b+t
    ∃ (r : Fin 6 ↪ Fin H) (pa : Fin a ↪ Fin H) (pb : Fin b ↪ Fin H) (ports : Fin t ↪ Fin H),
      pa src = r 1 ∧ pb dst = r 1 ∧ ports slot = r 0 ∧
      (∀ j, pa j ≠ r 0 ∧ pa j ≠ r 2) ∧ (∀ j, pb j ≠ r 0 ∧ pb j ≠ r 2) ∧
      ∀ (base : Stacks 6 prime) (A : Stacks a prime) (B : Stacks b prime) (worker : Stacks t prime),
      base.L 1 = A.L src → base.L 1 = B.L dst →
      ∃ S : Stacks H prime, embStk r S = base ∧
        (∀ j, S.L (pa j) = A.L j) ∧ (∀ j, j ≠ src → S.R (pa j) = A.R j) ∧
        (∀ j, S.L (pb j) = B.L j) ∧ (∀ j, j ≠ dst → S.R (pb j) = B.R j) ∧
        ∀ j, j ≠ slot → S.L (ports j) = worker.L j ∧ S.R (ports j) = worker.R j := by
  intro H
  let ra := Fin.castAddEmb a (n := 6)
  let rb := ra.trans (Fin.castAddEmb b)
  let r := rb.trans (Fin.castAddEmb t)
  let pa := ((Record.payloadBank (1 : Fin 6) src).trans (Fin.castAddEmb b)).trans (Fin.castAddEmb t)
  let pb := (Record.payloadBank (ra 1) dst).trans (Fin.castAddEmb t)
  let ports := Record.payloadBank (rb 0) slot
  have sa : pa src = r 1 := by simp [pa,r,rb,ra,Record.payloadBank_shared]
  have sb : pb dst = r 1 := by simp [pb,r,rb,Record.payloadBank_shared]
  have apartA (j : Fin a) (k : Fin 6) (ne : k ≠ 1) : pa j ≠ r k := by
    by_cases h : j = src
    · subst j; exact sa ▸ r.injective.ne ne.symm
    · simp [pa,r,rb,ra,Record.payloadBank_private _ _ _ h]
      intro eq
      have bad := congrArg Fin.val eq
      simp only [Fin.val_natAdd,Fin.val_castAdd,ra,Fin.castAddEmb_apply] at bad
      omega
  have apartB (j : Fin b) (k : Fin 6) (ne : k ≠ 1) : pb j ≠ r k := by
    by_cases h : j = dst
    · subst j; exact sb ▸ r.injective.ne ne.symm
    · simp [pb,r,rb,Record.payloadBank_private _ _ _ h]
      intro eq
      have bad := congrArg Fin.val eq
      simp only [Fin.val_natAdd,Fin.val_castAdd,ra,Fin.castAddEmb_apply] at bad
      omega
  refine ⟨r,pa,pb,ports,sa,sb,Record.payloadBank_shared ..,
    fun j => ⟨apartA j 0 (by decide),apartA j 2 (by decide)⟩,
    fun j => ⟨apartB j 0 (by decide),apartB j 2 (by decide)⟩,?_⟩
  intro base A B worker leftA leftB
  let S := appendBank (appendBank (appendBank base A) B) worker
  refine ⟨S,?_,?_,?_,?_,?_,?_⟩
  · cases base
    simp [embStk,r,rb,ra,S,appendBank,Function.comp_def]
  · intro j
    by_cases h : j = src
    · subst j; simpa [sa,r,rb,ra,S,appendBank] using leftA
    · simp [pa,S,appendBank,Record.payloadBank_private _ _ _ h]
  · intro j h; simp [pa,S,appendBank,Record.payloadBank_private _ _ _ h]
  · intro j
    by_cases h : j = dst
    · subst j; simpa [sb,r,rb,ra,S,appendBank] using leftB
    · simp [pb,S,appendBank,Record.payloadBank_private _ _ _ h]
  · intro j h; simp [pb,S,appendBank,Record.payloadBank_private _ _ _ h]
  · intro j h; simp [ports,S,appendBank,Record.payloadBank_private _ _ _ h]

end IntegerMultBounds.MathlibTM2.M6.BitNode
