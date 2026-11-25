module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedHeaderBank
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedAtomClock

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Node Cover
open RecursiveInterchangeLayout M8.RevMachine
open Shared50ModularControl (prime)

def controlPorts : Fin 11 ↪ Fin 25 := ⟨![16,0,17,1,18,19,20,21,22,23,24],by decide⟩

/-- Prepare the interval-specific headers from the parent width and its three
spectator dimensions. All four writes share one atom clock and one modulus. -/
theorem prepareInheritedHeaders {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 25 ↪ Fin T) (v : Descriptor) (lo hi w : ℕ) (width : v.width = 64*w)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (positive : 0 < volume prime v) :
    let controls := controlPorts.trans r
    let fields := (Fin.castAddEmb 9 (n := 16)).trans r
    let power := unaryModulusWord ((Fin.castAddEmb 1).trans controls)
    let setup := (inheritedAtomClock (atomClockPorts.trans controls)).seq (power.seq (uclear (controls 2)))
    let child := inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w)
    ∀ (u : HS T Q prime U) (S : Stacks T prime),
    (S.R (controls 0)).length = 1 → S.R (controls 10) = (Routines.hdr v 3).map bitSymbol →
    (∀ j, S.R (fields (parentDimPort j)) = (Routines.hdr v (dimensionField j)).map bitSymbol) →
    (∀ j : Fin 11, 1 ≤ j.val → j.val ≤ 9 → S.R (controls j) = []) →
    (∀ k : Fin 16, 5 ≤ k.val → S.R (fields k) = []) →
    ∃ z D n, z.user = u.user ∧ n ≤ 4000093*volume prime v ∧
      Exec body (setup.seq (LabelTraversal.sequence (inheritedFieldPrograms fields lo hi) (List.finRange 4)))
        (mk u S) n (mk z D) ∧ D.L = S.L ∧
      (∀ j, D.R (fields (changedPorts j)) = (Routines.hdr child (Fin.cases 3 dimensionField j)).map bitSymbol) ∧
      ∀ k, k ≠ fields 0 → k ≠ fields 1 → (∀ j, k ≠ fields (changedPorts j)) → D.R k = S.R k := by
  intro controls fields power setup child u S one input parent free scratch
  obtain ⟨a,n,user,price,run⟩ := inheritedAtomControls_exec body controls v w width u S one input free
  let B := {S with R := Function.update (Function.update S.R (fields 0) (List.replicate w tick)) (fields 1) (binSyms (prime^w).size (prime^w))}
  have keep k (h : k ≠ fields 0) (g : k ≠ fields 1) : B.R k = S.R k := by simp [B,h,g]
  have ready (k : Fin 16) (h : 2 ≤ k.val) : B.R (fields k) = S.R (fields k) :=
    keep _ (fields.injective.ne (by intro eq; subst k; contradiction)) (fields.injective.ne (by intro eq; subst k; contradiction))
  obtain ⟨z,D,m,last,cost,write,left,done,frame⟩ := inheritedFieldBank_exec body fields v lo hi w width ordered fits positive a B
    (by simp [B]) (by simp [B])
    (fun j => (ready _ ((by decide : ∀ j, 2 ≤ (parentDimPort j).val) j)).trans (parent j))
    (fun k h => (ready _ (by omega)).trans (scratch _ (by omega)))
    (fun j => (ready _ ((by decide : ∀ j, 2 ≤ (changedPorts j).val) j)).trans
      (scratch _ ((by decide : ∀ j, 5 ≤ (changedPorts j).val) j)))
  have bound := price.trans (inheritedAtomControls_cost v w width positive)
  exact ⟨z,D,n+m,last.trans user,by omega,run.seq write,left,done,
    fun k h g outside => (frame k outside).trans (keep k h g)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
