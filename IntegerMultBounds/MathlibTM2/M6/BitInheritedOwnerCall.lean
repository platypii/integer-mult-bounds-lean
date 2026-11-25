module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedSeedInstall
import IntegerMultBounds.MathlibTM2.Cover.FallbackGoodChildLayout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

open FlatCoordinateLayout (rank)
open M8.RevMachine (ext ext_apply)

local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Read the worker's transpose in parent coordinates. The head and tail
digits may occupy different positions and all spectator coordinates persist. -/
theorem digitPairTranspose_read {r : ℕ} (v : Descriptor) (width : v.width = r)
    (w : ℕ) (i j : Fin r) :
    let view := {(RecursiveInterchangeLayout.child (prime^w) 1 1 v i j) with width := w}
    ∀ (word : Fin (volume prime view) → ZMod 2)
      (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
      (mid : Fin v.between) (post : Fin v.afterD) (h t : Fin r → ZMod (prime^w)),
    let addr := fun x y => RecursiveInterchangeLayout.index (prime^w) v a row before (rank x).val mid (rank y).val post
    ext (Shared50RecursiveNodeRows.transpose (one_dvd view.rows) word)
      (addr (Function.update h i (t j)) (Function.update t j (h i))) = ext word (addr h t) := by
  intro view word a row before mid post h t addr
  apply digitPair_apply v width prime w rfl i j Prod.swap (ext word)
    (ext (Shared50RecursiveNodeRows.transpose (one_dvd view.rows) word)) h t a row before mid post before.isLt mid.isLt post.isLt
  intro pre hp middle hm after he x y
  let atCell (x y : ZMod (prime^w)) : RecursiveInterchangeScaling.Address view :=
    ⟨a,⟨row,by simp [view,RecursiveInterchangeLayout.child]⟩,
      ⟨pre,hp⟩,⟨x.val,x.val_lt⟩,⟨middle,hm⟩,⟨y.val,y.val_lt⟩,⟨after,he⟩⟩
  have read := Shared50RecursiveNodeTranspose.transpose_all (by decide : 0 < 1)
    (one_dvd view.rows) word (atCell x y)
  change Shared50RecursiveNodeRows.transpose _ word (RecursiveInterchangeScaling.index (atCell y x)) =
    word (RecursiveInterchangeScaling.index (atCell x y)) at read
  rw [← ext_apply (Shared50RecursiveNodeRows.transpose (one_dvd view.rows) word) (RecursiveInterchangeScaling.index (atCell y x)),
    ← ext_apply word (RecursiveInterchangeScaling.index (atCell x y))] at read
  simpa only [RecursiveInterchangeScaling.index_val,atCell,view,Prod.swap] using read

/-- Widening the owner's trailing field before selecting digits gives the
same descriptor as carrying those extra cells through the worker. -/
theorem digitPairView_widen (v : Descriptor) (lo hi w copies : ℕ) (ij : Fin 64 × Fin 64) :
    headerView {v with afterD := v.afterD*copies} lo hi w (.digits ij) =
      {(headerView v lo hi w (.digits ij)) with afterD := (headerView v lo hi w (.digits ij)).afterD*copies} := by
  simp [headerView,RecursiveInterchangeLayout.child,Nat.mul_assoc]

/-- Start an interval or digit-pair exchange from the parent's headers on the owner's
live tape. Setup and cleanup add a linear charge to the single child call. -/
theorem inheritedOwnerCall {Config P U : Type} {N Q : ℕ} (lo hi : ℕ)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (v : Config → Descriptor) (w : Config → ℕ)
    (width : ∀ c, (v c).width = 64*w c) (live : ∀ c, 0 < volume prime (v c))
    (cut : Config → List (Fin (prime+4))) (L : ℕ) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c))
    (body : P → Pr P (72+N) Q prime U) (entry : P) (budget : Config → ℕ)
    (selection : HeaderSelection := .interval) :
    let lane := fun c => headerView (v c) lo hi (w c) selection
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
      (∀ j, S.L (r (headerScratch j)) = []) →
      RecordPayload (bank slot) (fun _ => blank) 0 word S →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*volume prime (v c)+budget c) ∧ RecordPayload (bank slot) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd (wide c).rows) word) F ∧
        ∀ k, k ≠ bank slot → F.L k = S.L k ∧ F.R k = S.R k := by
  intro lane wide workers
  obtain ⟨rate,compile⟩ := installInheritedWorkerSeed (U := U) (Q := Q) (N := N)
    lo hi ordered fits v w width live cut L cutFits selection
  refine ⟨rate+(4*((72+N)+6)+1),?_⟩
  intro T r bank spare apart outside free host slot
  obtain ⟨setup,install⟩ := compile host r bank spare apart outside free
  let workBank := bank.trans (Equiv.swap (bank slot) spare).toEmbedding
  let scratch := headerScratch.trans r
  let work := List.ofFn workBank ++ List.ofFn scratch
  have workApart (i j) : workBank i ≠ r j := by
    by_cases h : i = slot
    · subst i; simpa [workBank] using free j
    · exact (show workBank i = bank i from Equiv.swap_apply_of_ne_of_ne (bank.injective.ne h) (outside i)) ▸ apart i j
  have unique : work.Nodup := List.nodup_append.mpr
    ⟨List.nodup_ofFn.mpr workBank.injective,List.nodup_ofFn.mpr scratch.injective,by
      intro k hk l hl eq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      exact workApart i (headerScratch j) eq⟩
  have ownerOff : bank slot ∉ work := by
    simp only [work,List.mem_append,List.mem_ofFn,not_or,not_exists]
    constructor
    · intro i hi
      change Equiv.swap (bank slot) spare (bank i) = bank slot at hi
      have eq := congrArg (Equiv.swap (bank slot) spare) hi
      exact outside i (by simpa using eq)
    · exact fun j => (apart slot (headerScratch j)).symm
  refine ⟨(setup.seq (embProg bank id (body entry))).seq (clearWorkTapes work),?_⟩
  intro c word u S headers unit fresh empty tmp scratchLeft stored
  obtain ⟨a,D,n,ran,user,paid,ready,payload,setupFrame⟩ := install c u S headers unit fresh empty tmp
  have carried : RecordPayload slot (fun _ => blank) 0 word (embStk bank D) := by
    intro z
    change readAt blank (D.L (bank slot)) (D.R (bank slot)) _ = _
    rw [show D.L (bank slot) = S.L (bank slot) from payload.1,
      show D.R (bank slot) = S.R (bank slot) from payload.2]
    exact stored z
  obtain ⟨b,B,m,child,cost,same,out⟩ := seededInheritedWorker body entry (lane c) (cut c) (workers c)
    word (embDn bank a) (embStk bank D) carried ready
  obtain ⟨z,F,call,_,last,view,frame⟩ := exec_emb (body' := host) (ι := id) bank.injective
    (fun _ => rfl) child a rfl D rfl
  have bounded : CleanupBound (embStk bank D) (embStk bank F) m (budget c) := by
    rw [view]; exact cost
  have result : RecordPayload (bank slot) (fun _ => blank) 0 (Shared50RecursiveNodeRows.transpose (one_dvd (wide c).rows) word) F := by
    change RecordPayload slot (fun _ => blank) 0 _ (embStk bank F)
    rwa [view]
  obtain ⟨y,userY,clear⟩ := clearWorkTapes_exec host work unique z F
  let G : Stacks T prime := {F with L := fun j => if j ∈ work then [] else F.L j,
                                    R := fun j => if j ∈ work then [] else F.R j}
  have initial (k) (hk : k ∈ work) : S.L k = [] ∧ S.R k = [] := by
    rcases List.mem_append.mp hk with worker | header
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp worker
      by_cases h : i = slot
      · subst i; simpa [workBank] using tmp
      · have eq : workBank i = bank i := Equiv.swap_apply_of_ne_of_ne (bank.injective.ne h) (outside i)
        rw [eq]; exact empty i h
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp header
      exact ⟨scratchLeft j, fresh _ ((by decide : ∀ j, headerScratch j ≠ 16) j)
        ((by decide : ∀ j i, headerScratch j ≠ parentHeaderSources i) j)⟩
  have stock : tapeCharge cleanupWeight work S = 4*((72+N)+6) := by
    unfold tapeCharge
    rw [List.map_congr_left (g := fun _ => 4) (fun j hj => by simp [cleanupWeight,(initial j hj).1,(initial j hj).2])]
    rw [List.map_const']
    simp [work,Nat.mul_comm]
  have cost := cleanupBound_clearBank work unique (paid.seq (bounded.place bank frame))
    (Nat.le_refl (tapeCharge cleanupWeight work F+1)) (F := G) (fun j hj => by simp [G,hj])
    (fun j => by by_cases hj : j ∈ work <;> simp [G,hj])
  rw [stock] at cost
  refine ⟨y,G,_,(ran.seq call).seq clear,userY.trans (last.trans (same.trans user)),?_,?_,?_⟩
  · intro js nd
    have bound := cost js nd
    have linear := Nat.mul_le_mul_left (4*((72+N)+6)+1) (live c)
    rw [Nat.add_mul]
    simp only [Nat.mul_one] at linear
    simp only [tapeCharge,cleanupWeight] at bound ⊢
    omega
  · intro k; simpa [G,ownerOff] using result k
  · intro k notOwner
    by_cases hw : k ∈ work
    · simpa [G,hw] using And.intro (initial k hw).1.symm (initial k hw).2.symm
    have miss (i) : workBank i ≠ k := fun eq => hw (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,eq⟩))
    have hs : k ≠ spare := by
      have := miss slot
      simpa [workBank,ne_comm] using this
    have hb (i) : bank i ≠ k := by
      by_cases h : i = slot
      · exact h ▸ notOwner.symm
      · exact (show workBank i = bank i from Equiv.swap_apply_of_ne_of_ne (bank.injective.ne h) (outside i)) ▸ miss i
    have kept := setupFrame k hs (fun j eq => hw (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,eq⟩))) hb
    simpa [G,hw] using And.intro ((frame k hb).1.trans kept.1) ((frame k hb).2.trans kept.2)

end IntegerMultBounds.MathlibTM2.M6.BitNode
