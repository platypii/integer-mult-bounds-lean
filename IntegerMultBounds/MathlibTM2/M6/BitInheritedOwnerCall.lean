module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedSeedInstall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Start an interval or digit-pair exchange from the parent's headers on the owner's
live tape. Setup and cleanup add a linear charge to the single child call. -/
theorem inheritedOwnerCall {Config P U : Type} {N Q : ℕ} (lo hi : ℕ)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (v : Config → Descriptor) (w : Config → ℕ)
    (width : ∀ c, (v c).width = 64*w c) (live : ∀ c, 0 < volume prime (v c))
    (cut : Config → List (Fin (prime+4))) (L : ℕ) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c))
    (body : P → Pr P (72+N) Q prime U) (entry : P) (budget : Config → ℕ)
    (pair : Option (Fin 64 × Fin 64) := none) :
    let lane := fun c => headerView (v c) lo hi (w c) pair
    let wide := fun c => {lane c with afterD := (lane c).afterD*142080}
    (∀ c, IntervalWorkerExec body entry (lane c) 0 0 (budget c) (cut c)) →
    ∃ rate : ℕ, ∀ {T : ℕ} (r : Fin 28 ↪ Fin T) (bank : Fin (72+N) ↪ Fin T) (spare : Fin T),
      (∀ i j, bank i ≠ r j) → (∀ i, bank i ≠ spare) → (∀ j, spare ≠ r j) →
    let host := fun p => embProg bank id (body p)
    let slot := (24 : Fin 72).castAdd N
    ∃ code, ∀ c (word : Fin (volume prime (wide c)) → ZMod 2) u S,
      (∀ j, S.R (r (parentHeaderSources j)) = intervalSeedWords (v c) (cut c) j) →
      (S.R (r 16)).length = 1 → (∀ k : Fin 28, k ≠ 16 → (∀ j, k ≠ parentHeaderSources j) → S.R (r k) = []) →
      (∀ i, i ≠ slot → S.L (bank i) = [] ∧ S.R (bank i) = []) → S.L spare = [] ∧ S.R spare = [] →
      S.L (bank slot) = [] → S.R (bank slot) = List.ofFn (fun k => SparseRoleCircuit.encode (word k)) →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*volume prime (v c)+budget c) ∧ RecordPayload (bank slot) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd (wide c).rows) word) F := by
  intro lane wide workers
  obtain ⟨rate,compile⟩ := installInheritedWorkerSeed (U := U) (Q := Q) (N := N)
    lo hi ordered fits v w width live cut L cutFits pair
  refine ⟨rate,?_⟩
  intro T r bank spare apart outside free host slot
  obtain ⟨setup,install⟩ := compile host r bank spare apart outside free
  refine ⟨setup.seq (embProg bank id (body entry)),?_⟩
  intro c word u S headers unit fresh empty tmp left right
  obtain ⟨a,D,n,ran,user,paid,ready,payload,_⟩ := install c u S headers unit fresh empty tmp
  obtain ⟨b,B,m,child,cost,same,out⟩ := seededInheritedWorker body entry (lane c) (cut c) (workers c)
    word (embDn bank a) (embStk bank D) (payload.1.trans left) (payload.2.trans right) ready
  obtain ⟨z,F,call,_,last,view,frame⟩ := exec_emb (body' := host) (ι := id) bank.injective
    (fun _ => rfl) child a rfl D rfl
  have bounded : CleanupBound (embStk bank D) (embStk bank F) m (budget c) := by
    rw [view]; exact cost
  refine ⟨z,F,n+m,ran.seq call,last.trans (same.trans user),paid.seq (bounded.place bank frame),?_⟩
  change RecordPayload slot (fun _ => blank) 0 _ (embStk bank F)
  rwa [view]

end IntegerMultBounds.MathlibTM2.M6.BitNode
