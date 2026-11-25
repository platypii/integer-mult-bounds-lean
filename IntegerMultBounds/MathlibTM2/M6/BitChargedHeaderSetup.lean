module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedHeaderSetup
public import IntegerMultBounds.MathlibTM2.M6.BitCleanupBound
import IntegerMultBounds.MathlibTM2.Host.ClosedProgramStock

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Compile an interval's header setup once. Its cleanup charge on any
surrounding bank is linear in the parent volume. -/
theorem chargedInheritedHeaderSources {U : Type} {Q : ℕ} (lo hi : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ 64)
    (selection : HeaderSelection := .interval) :
    ∃ rate : ℕ, ∀ {P : Type} {T : ℕ} (body : P → Pr P T Q prime U) (r : Fin 28 ↪ Fin T),
    ∃ code, ∀ (v : Descriptor) (w : ℕ), v.width = 64*w → 0 < volume prime v →
    ∀ (cut : List (Fin (prime+4))) (u : HS T Q prime U) (S : Stacks T prime),
    let child := headerView v lo hi w selection
    (∀ j, S.R (r (parentHeaderSources j)) = Fin.cases cut (fun i => (Routines.hdr v i).map bitSymbol) j) →
    (S.R (r 16)).length = 1 →
    (∀ k : Fin 28, k ≠ 16 → (∀ j, k ≠ parentHeaderSources j) → S.R (r k) = []) →
    ∃ z D n, Exec body code (mk u S) n (mk z D) ∧ z.user = u.user ∧ CleanupBound S D n (rate*volume prime v) ∧
      (∀ j, D.R (r (childHeaderSources j)) =
        Fin.cases cut (fun i => (Routines.hdr child i).map bitSymbol) j) ∧
      ∀ k, (∀ j, r (headerScratch j) ≠ k) → D.L k = S.L k ∧ D.R k = S.R k := by
  let idPort := Function.Embedding.refl (Fin 28)
  obtain ⟨prog,run⟩ := inheritedHeaderSources_exec (Empty.elim : Empty → Pr Empty 28 Q prime U) idPort lo hi ordered fits selection
  let c := 1+6*Fast.Main.mnProgPush prog
  refine ⟨c*4000093,?_⟩
  intro P T body r
  refine ⟨embProg r Empty.elim prog,?_⟩
  intro v w width pos cut u S child sources unit free
  obtain ⟨a,B,n,user,time,exec,left,ready,unchanged⟩ := run v w width pos cut (embDn r u) (embStk r S) sources unit free
  obtain ⟨z,D,placed,_,same,view,off⟩ := exec_emb (body' := body) (ι := Empty.elim) r.injective
    (fun f => nomatch f) exec u rfl S rfl
  have cost := nativeCleanupBound placed (embProg_native (e := (r : Fin 28 → Fin T)) Empty.elim prog
    (WordCmd.empty_native prog))
  refine ⟨z,D,n,placed,same.trans user,?_,?_,?_⟩
  · intro js unique
    apply (cost js unique).trans
    apply Nat.add_le_add_left
    change c*n ≤ c*4000093*volume prime v
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c time
  · intro j
    exact (congrArg (fun s : Stacks 28 prime => s.R (childHeaderSources j)) view).trans (ready j)

  · intro k untouched
    by_cases inside : ∃ i, r i = k
    · obtain ⟨i,rfl⟩ := inside
      exact ⟨(congrArg (fun s : Stacks 28 prime => s.L i) view).trans (congrFun left i),
        (congrArg (fun s : Stacks 28 prime => s.R i) view).trans
          (unchanged i (fun j eq => untouched j (congrArg r eq.symm)))⟩
    · exact off k (not_exists.mp inside)

/-- One cleanup coefficient covers every head–tail digit pair. The complete
six-field view and the cutoff are available at the child source ports. -/
theorem chargedDigitPairHeaders {U : Type} {Q : ℕ} :
    ∃ rate : ℕ, ∀ (ij : Fin 64 × Fin 64), ∀ {P : Type} {T : ℕ} (body : P → Pr P T Q prime U) (r : Fin 28 ↪ Fin T),
    ∃ code, ∀ (v : Descriptor) (w : ℕ), v.width = 64*w → 0 < volume prime v →
    ∀ (cut : List (Fin (prime+4))) (u : HS T Q prime U) (S : Stacks T prime),
    let child := {(RecursiveInterchangeLayout.child (prime^w) 1 1 v ij.1 ij.2) with width := w}
    (∀ j, S.R (r (parentHeaderSources j)) = Fin.cases cut (fun i => (Routines.hdr v i).map bitSymbol) j) →
    (S.R (r 16)).length = 1 →
    (∀ k : Fin 28, k ≠ 16 → (∀ j, k ≠ parentHeaderSources j) → S.R (r k) = []) →
    ∃ z D n, Exec body code (mk u S) n (mk z D) ∧ z.user = u.user ∧ CleanupBound S D n (rate*volume prime v) ∧
      (∀ j, D.R (r (childHeaderSources j)) =
        Fin.cases cut (fun i => (Routines.hdr child i).map bitSymbol) j) ∧
      ∀ k, (∀ j, r j ≠ k) → D.L k = S.L k ∧ D.R k = S.R k := by
  classical
  choose cost compile using fun ij : Fin 64 × Fin 64 =>
    chargedInheritedHeaderSources (U := U) (Q := Q) 0 0 le_rfl (Nat.zero_le _) (.digits ij)
  obtain ⟨rate,bound⟩ := Finite.exists_le cost
  refine ⟨rate,?_⟩
  intro ij P T body r
  obtain ⟨code,run⟩ := compile ij body r
  refine ⟨code,?_⟩
  intro v w width live cut u S child words unit spare
  obtain ⟨z,D,n,ran,user,paid,ready,off⟩ := run v w width live cut u S words unit spare
  refine ⟨z,D,n,ran,user,?_,ready,fun k outside => off k (fun j => outside (headerScratch j))⟩
  intro js nd
  exact (paid js nd).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bound ij)) _)

end IntegerMultBounds.MathlibTM2.M6.BitNode
