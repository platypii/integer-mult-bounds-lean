module

public import IntegerMultBounds.MathlibTM2.M6.BitChargedHeaderSetup
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedHeaderLoader

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

theorem digitPairView_volume (v : Descriptor) (lo hi w : ℕ) (width : v.width = 64*w)
    (ij : Fin 64 × Fin 64) : volume prime (headerView v lo hi w (.digits ij)) = volume prime v := by
  have same := child_volume_div (prime^w) 1 1 {v with width := 64} ij.1 ij.2 rfl (by decide) (one_dvd _)
  simpa [headerView, volume, RecursiveInterchangeLayout.child, ← pow_mul, width, Nat.mul_comm 64 w] using same

theorem rankView_volume (v : Descriptor) (lo hi w : ℕ) (width : v.width = 64*w)
    (r : Fin 65) : volume prime (headerView v lo hi w (.rank r)) = volume prime v := by
  have split : r.val+(64-r.val) = 64 := by omega
  have same := Cover.Fallback.rankDescriptor_volume (M := prime^w) {v with width := 64} split.symm
  simpa [headerView,volume,Cover.Fallback.rankDescriptor,width,← pow_mul,Nat.mul_comm w] using same

/-- Install the child's dispatch seed directly from the parent's seven
words while the owner payload stays on its tape. Only the temporary header bank and the child's private tapes change. -/
theorem installInheritedWorkerSeed {Config U : Type} {N Q : ℕ} (lo hi : ℕ)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (v : Config → Descriptor) (w : Config → ℕ)
    (width : ∀ c, (v c).width = 64*w c) (live : ∀ c, 0 < volume prime (v c))
    (cut : Config → List (Fin (prime+4))) (L : ℕ) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c))
    (selection : HeaderSelection := .interval) :
    let lane := fun c => headerView (v c) lo hi (w c) selection
    ∃ rate : ℕ, ∀ {P : Type} {T : ℕ} (body : P → Pr P T Q prime U) (r : Fin 28 ↪ Fin T)
      (bank : Fin (72+N) ↪ Fin T) (spare : Fin T), (∀ i j, bank i ≠ r j) →
      (∀ i, bank i ≠ spare) → (∀ j, spare ≠ r j) →
    let slot := (24 : Fin 72).castAdd N
    ∃ code, ∀ c u S, (∀ j, S.R (r (parentHeaderSources j)) = intervalSeedWords (v c) (cut c) j) →
      (S.R (r 16)).length = 1 → (∀ k : Fin 28, k ≠ 16 → (∀ j, k ≠ parentHeaderSources j) → S.R (r k) = []) →
      (∀ i, i ≠ slot → S.L (bank i) = [] ∧ S.R (bank i) = []) → S.L spare = [] ∧ S.R spare = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n (rate*volume prime (v c)) ∧
        (∀ i, i ≠ slot → F.L (bank i) = (inheritedWorkerSeed N (lane c) (cut c)).L i ∧
          F.R (bank i) = (inheritedWorkerSeed N (lane c) (cut c)).R i) ∧
        (F.L (bank slot) = S.L (bank slot) ∧ F.R (bank slot) = S.R (bank slot)) ∧
        ∀ k, k ≠ spare → (∀ j, r (headerScratch j) ≠ k) → (∀ i, bank i ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  intro lane
  have size c : volume prime (lane c) = volume prime (v c) := by
    cases selection with
    | interval =>
      apply inheritedInterval_volume
      rw [← Nat.add_mul,← Nat.add_mul,show lo+(hi-lo)+(64-hi) = 64 by omega,width c]
    | digits ij => exact digitPairView_volume (v c) lo hi (w c) (width c) ij
    | rank r => exact rankView_volume (v c) lo hi (w c) (width c) r
  have bill c := inheritedHeaderBill (lane c) (by rw [size]; exact live c) (cut c)
  obtain ⟨copy,loader⟩ := inheritedWorkerLoader N lane cut (fun c => volume prime (v c)) live (139+8*L)
    (fun c => by
      have bound := bill c
      rw [size] at bound
      have length := Nat.mul_le_mul_left 8 (cutFits c)
      have pos := live c
      rw [Nat.add_mul,Nat.mul_assoc]
      omega)
  obtain ⟨prep,compile⟩ := chargedInheritedHeaderSources (U := U) (Q := Q) lo hi ordered fits selection
  refine ⟨prep+copy,?_⟩
  intro P T body r bank spare apart outside freeSpare slot
  let target := bank.trans (Equiv.swap (bank slot) spare).toEmbedding
  have diverted : target slot = spare := Equiv.swap_apply_left ..
  have usual i (h : i ≠ slot) : target i = bank i :=
    Equiv.swap_apply_of_ne_of_ne (bank.injective.ne h) (outside i)
  have away (i) (k : Fin T) (hs : spare ≠ k) (others : ∀ j, j ≠ slot → bank j ≠ k) : target i ≠ k := by
    by_cases h : i = slot
    · subst i; rwa [diverted]
    · rw [usual i h]; exact others i h
  obtain ⟨setup,generate⟩ := compile body r
  obtain ⟨install,load⟩ := loader body target (r ∘ childHeaderSources) (fun i j => away i _ (freeSpare _) (fun k _ => apart k _))
  refine ⟨setup.seq install,?_⟩
  intro c u S headers unit fresh blank emptySpare
  obtain ⟨a,D,n,ran,user,cost,words,off⟩ := generate (v c) (w c) (width c) (live c) (cut c) u S headers unit fresh
  have empty i : D.L (target i) = [] ∧ D.R (target i) = [] := by
    have keep := off (target i) (fun j => (away i _ (freeSpare (headerScratch j)) (fun k _ => apart k (headerScratch j))).symm)
    have before : S.L (target i) = [] ∧ S.R (target i) = [] := by
      by_cases h : i = slot
      · subst i; rwa [diverted]
      · rw [usual i h]; exact blank i h
    exact ⟨keep.1.trans before.1,keep.2.trans before.2⟩
  obtain ⟨z,F,m,exec,same,paid,ready,frame⟩ := load c a D words empty
  have payload := frame (bank slot) (fun i => away i _ (outside slot).symm (fun j h => bank.injective.ne h))
  have old := off (bank slot) (fun j => (apart slot (headerScratch j)).symm)
  refine ⟨z,F,_,ran.seq exec,same.trans user,?_,fun i h => usual i h ▸ ready i,
    ⟨payload.1.trans old.1,payload.2.trans old.2⟩,?_⟩
  · simpa only [Nat.add_mul] using cost.seq paid
  · intro k hs hr hb
    have kept := frame k (fun i => away i _ hs.symm (fun j _ => hb j))
    exact ⟨kept.1.trans (off k hr).1,kept.2.trans (off k hr).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
