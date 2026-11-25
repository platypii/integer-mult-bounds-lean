module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteScalar

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Earlier private tapes stay empty after a later window. Even a tape used
again is empty at the later return. -/
theorem ScalarWindowReturn.seq {T V fan xs ys x y a b} {S D F : Stacks T prime}
    (first : ScalarWindowReturn (V := V) fan xs x a S D)
    (last : ScalarWindowReturn (V := V) fan ys y b D F) (off : ∀ j ∈ xs, j ∉ Set.range fan) :
    ScalarWindowReturn fan (xs++ys) y (a+b) S F := by
  refine ⟨last.fanData,last.words,?_,?_,?_⟩
  · intro i port
    have h := first.counters i
    have g := last.counters i
    change cleanupWeight (F.L port) (F.R port) ≤ cleanupWeight (S.L port) (S.R port)+(a+b)
    exact (g.trans (Nat.add_le_add_right h b)).trans_eq (Nat.add_assoc ..)
  · intro j mem
    by_cases hit : j ∈ ys
    · exact last.empty j hit
    have old := (List.mem_append.mp mem).resolve_right hit
    have keep := last.frame j (off j old) hit
    exact ⟨keep.1.trans (first.empty j old).1,keep.2.trans (first.empty j old).2⟩
  · intro j hf mem
    have keep := last.frame j hf (fun h => mem (List.mem_append_right _ h))
    have old := first.frame j hf (fun h => mem (List.mem_append_left _ h))
    exact ⟨keep.1.trans old.1,keep.2.trans old.2⟩

/-- Execute the scalar schedule in list order. Each window receives the exact
owner data, cleared tapes, and cumulative counter bound of its prefix. -/
private theorem scheduledScalarWindows {P U I : Type} {T Q V : ℕ}
    (host : P → Pr P T Q prime U) (code : I → Pr P T Q prime U)
    (fan : Fin (142081+2) ↪ Fin T) (work : I → List (Fin T)) (growth price : I → ℕ)
    (effect : I → (Fin 142081 → Fin V → ZMod 2) → (Fin 142081 → Fin V → ZMod 2))
    (off : ∀ i j, j ∈ work i → j ∉ Set.range fan)
    (order : List I) (x : Fin 142081 → Fin V → ZMod 2) (u : HS T Q prime U) (S : Stacks T prime)
    (compact : ScalarWindowReturn fan [] x 0 S S)
    (step : ∀ pre i tail, order = pre++i::tail → ∀ v D,
      ScalarWindowReturn fan (pre.flatMap work) (pre.foldl (fun d j => effect j d) x)
        ((pre.map growth).sum) S D →
      ∃ z F n, Exec host (code i) (mk v D) n (mk z F) ∧ z.user = v.user ∧
        CleanupBound D F n (price i) ∧ ScalarWindowReturn fan (work i)
          (effect i (pre.foldl (fun d j => effect j d) x)) (growth i) D F) :
    ∃ z F n, Exec host (order.foldr (fun i p => (code i).seq p) (.act .done)) (mk u S) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound S F n ((order.map price).sum+1) ∧
      ScalarWindowReturn fan (order.flatMap work) (order.foldl (fun d i => effect i d) x)
        ((order.map growth).sum) S F := by
  have run (rest pre : List I) (split : order = pre++rest) (v : HS T Q prime U) (D : Stacks T prime)
      (ready : ScalarWindowReturn fan (pre.flatMap work) (pre.foldl (fun d i => effect i d) x)
        ((pre.map growth).sum) S D) :
      ∃ z F n, Exec host (rest.foldr (fun i p => (code i).seq p) (.act .done)) (mk v D) n (mk z F) ∧
        z.user = v.user ∧ CleanupBound D F n ((rest.map price).sum+1) ∧
        ScalarWindowReturn fan (order.flatMap work) (order.foldl (fun d i => effect i d) x)
          ((order.map growth).sum) S F := by
    induction rest generalizing pre v D with
    | nil =>
      simp only [List.append_nil] at split
      exact ⟨v,D,1,Exec.act ..,rfl,fun _ _ => by simp; omega,split ▸ ready⟩
    | cons i tail ih =>
      obtain ⟨z,F,n,exec,user,paid,result⟩ := step pre i tail split v D ready
      have next := ready.seq result (by
        intro k hk
        obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hk
        exact off j k hj)
      obtain ⟨last,G,t,finish,same,bill,done⟩ := ih (pre++[i]) (by simpa using split) z F
        (by simpa [List.flatMap_append,List.foldl_append] using next)
      refine ⟨last,G,_,exec.seq finish,same.trans user,?_,done⟩
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using paid.seq bill
  exact run order [] (by simp) u S compact

/-- Recover the next window's caller controls and private tape contents from
the return of a prefix of distinct windows. -/
theorem ScalarWindowReturn.nextWindow {I : Type} {T V : ℕ} {order pre tail : List I} {i : I}
    (distinct : order.Nodup) (split : order = pre++i::tail)
    {fan : Fin (142081+2) ↪ Fin T} {work : I → List (Fin T)} {data growth S D}
    {p : CutoffNodeInput} (cells : V = p.cells)
    (prior : ScalarWindowReturn (V := V) fan (pre.flatMap work) data (growth*p.cells) S D)
    {base fixed out returned aux slots rate parent}
    (initial : SiteMoveReady base fixed out returned aux slots p rate S parent) (large : 6 ≤ rate)
    (outside : ∀ i k, k ∈ work i → k ∉ Set.range fan)
    (disjoint : ∀ i j, i ≠ j → (work i).Disjoint (work j))
    (baseIn : ∀ k, k ≠ rowSource → base k ∈ work i) (outIn : ∀ k, out k ∈ work i)
    (common : ∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ j, k ∉ work j) :
    SiteMoveReady base fixed out returned aux slots p (rate+growth) D parent ∧
    (∀ k ∈ work i, D.L k = S.L k ∧ D.R k = S.R k) ∧ D.L (aux 0) = S.L (aux 0) := by
  have fresh : i ∉ pre := by
    have nd : (pre++i::tail).Nodup := split ▸ distinct
    exact fun h => (List.nodup_append.mp nd).2.2 i h i List.mem_cons_self rfl
  have unused k (h : k ∈ work i) : k ∉ pre.flatMap work := by
    intro used
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp used
    exact disjoint i j (fun e => fresh (e ▸ hj)) h mem
  have localOff k (h : k ∈ work i) := And.intro (outside i k h) (unused k h)
  have sharedOff k (h : k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) :
      k ∉ Set.range fan ∧ k ∉ pre.flatMap work := by
    refine ⟨(common k h).1,?_⟩
    rintro mem
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp mem
    exact (common k h).2 j hj
  have ready := prior.nextReady cells initial large
    (fun k hk => localOff _ (baseIn k hk))
    (fun k => sharedOff _ (Or.inl ⟨k,rfl⟩))
    (fun k => sharedOff _ (Or.inr (Or.inl ⟨k,rfl⟩)))
    (fun k => localOff _ (outIn k))
    (fun k => sharedOff _ (Or.inr (Or.inr ⟨k,rfl⟩)))
  have auxAt := sharedOff (aux 0) (Or.inr (Or.inr ⟨0,rfl⟩))
  exact ⟨ready,fun k hk => prior.frame k (outside i k hk) (unused k hk),(prior.frame _ auxAt.1 auxAt.2).1⟩

/-- Compose the installed MOVE windows on either side of COPY on the
existing procedure table. Each literal window price appears once. -/
theorem installedSitePhase {P U : Type} {T Q w W : ℕ} (stage : Fin 9) (phase : StageRun)
    (afterCopy : Bool) (host : P → Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    let order := List.finRange (selectedPhaseSchedule afterCopy).1.length
    let applyMove := selectedMoveOutput (w := w) (W := W) stage phase afterCopy
    ∀ (code : J → Pr P T Q prime U) (work : J → List (Fin T)) (growth price : J → ℕ),
    (∀ i j, j ∈ work i → j ∉ Set.range fan) →
    ∀ x u S, ScalarWindowReturn fan [] x 0 S S →
    (∀ pre i tail, order = pre++i::tail → ∀ v D,
      ScalarWindowReturn fan (pre.flatMap work) (pre.foldl (fun d j => applyMove j d) x)
        ((pre.map growth).sum) S D →
      ∃ z F n, Exec host (code i) (mk v D) n (mk z F) ∧ z.user = v.user ∧
        CleanupBound D F n (price i) ∧ ScalarWindowReturn fan (work i)
          (applyMove i (pre.foldl (fun d j => applyMove j d) x)) (growth i) D F) →
    ∃ z F n, Exec host (order.foldr (fun i p => (code i).seq p) (.act .done)) (mk u S) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound S F n ((List.ofFn price).sum+1) ∧
      ScalarWindowReturn fan (order.flatMap work) (invocationPhaseOutput stage phase afterCopy x)
        ((List.ofFn growth).sum) S F := by
  intro J order applyMove code work growth price off x u S compact step
  obtain ⟨z,F,n,exec,user,bill,result⟩ := scheduledScalarWindows host code fan work growth price
    applyMove off order x u S compact step
  let X := Fin 142081 → Fin ((prime^w)^16*W) → ZMod 2
  have trace (js : List J) (a : X) :
      js.foldr (fun i tail d => ∃ b, b = applyMove i d ∧ tail b)
        (fun d => d = js.foldl (fun d i => applyMove i d) a) a := by
    induction js generalizing a with
    | nil => rfl
    | cons i js ih => exact ⟨_,rfl,ih _⟩
  have final := (invocationPhaseOutput_fold stage phase afterCopy x
    (fun d => d = order.foldl (fun d i => applyMove i d) x)).mp (by simpa only [InvocationPhaseTrace] using trace order x)
  refine ⟨z,F,n,exec,user,?_,?_⟩
  · simpa only [List.ofFn_eq_map] using bill
  · simpa only [final,List.ofFn_eq_map] using result

/-- Seed all windows at phase entry. Disjoint private banks retain the seed
until their turn, and the sum of the scalar rates bounds both fan counters. -/
theorem preparedSitePhase {P U : Type} {T Q : ℕ} (stage : Fin 9) (phase : StageRun)
    (afterCopy : Bool) (host : P → Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T)
    (p : CutoffNodeInput) (rate : ℕ) (large : 600 ≤ rate) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    let order := List.finRange (selectedPhaseSchedule afterCopy).1.length
    let W := p.stageWidth
    let applyMove := selectedMoveOutput (w := p.w+1) (W := W) stage phase afterCopy
    ∀ (code : J → Pr P T Q prime U) (work : J → List (Fin T)) (scalarRate price : J → ℕ)
      (base : J → Fin rowT ↪ Fin T) (out : J → Fin (142081+2) ↪ Fin T)
      (fixed : Fin rowT ↪ Fin T) (returned : Fin (142081+2) ↪ Fin T)
      (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (parent : J → Stacks rowT prime),
    let limit := rate+(List.ofFn scalarRate).sum
    (∀ i k, k ∈ work i → k ∉ Set.range fan) →
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) →
    (∀ i k, k ≠ rowSource → base i k ∈ work i) → (∀ i k, out i k ∈ work i) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ i, k ∉ work i) →
    ∀ x u S, ScalarWindowReturn fan [] x 0 S S →
    (∀ i, SiteMoveReady (base i) fixed (out i) returned aux slots p rate S (parent i)) →
    (∀ i data v D, HelperFan fan data D →
      (∀ k ∈ work i, D.L k = S.L k ∧ D.R k = S.R k) →
      D.L (aux 0) = S.L (aux 0) →
      (∀ k : Fin 142081, cleanupWeight (D.L (fan (k.castAdd 2))) (D.R (fan (k.castAdd 2))) ≤ limit*p.cells) →
      SiteMoveReady (base i) fixed (out i) returned aux slots p limit D (parent i) →
      ∃ z F n, Exec host (code i) (mk v D) n (mk z F) ∧ z.user = v.user ∧
        CleanupBound D F n (price i) ∧ ScalarWindowReturn fan (work i) (applyMove i data)
          (scalarRate i*p.cells) D F) →
    ∃ z F n, Exec host (order.foldr (fun i a => (code i).seq a) (.act .done)) (mk u S) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound S F n ((List.ofFn price).sum+1) ∧
      ScalarWindowReturn fan (order.flatMap work) (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x)
        ((List.ofFn scalarRate).sum*p.cells) S F := by
  intro J order W applyMove code work scalarRate price base out fixed returned aux slots parent limit
    outside disjoint baseIn outIn common x u S compact initial step
  let growth := fun i => scalarRate i*p.cells
  have total (ls : List J) : (ls.map growth).sum = (ls.map scalarRate).sum*p.cells := by
    induction ls with
    | nil => simp
    | cons i ls ih => simp [growth,ih,Nat.add_mul]
  have eq : (List.ofFn growth).sum = (List.ofFn scalarRate).sum*p.cells := by
    simpa only [List.ofFn_eq_map] using total order
  rw [← eq]
  apply installedSitePhase stage phase afterCopy host fan code work growth price outside x u S compact
  intro pre i tail split v D prior
  rw [total] at prior
  have cells : (prime^(p.w+1))^16*W = p.cells := p.stageCells
  obtain ⟨ready,keep,tmp⟩ := prior.nextWindow (List.nodup_finRange _) split cells (initial i) (by omega)
    outside disjoint (baseIn i) (outIn i) common
  have le : rate+(pre.map scalarRate).sum ≤ limit := by
    dsimp only [limit]
    rw [List.ofFn_eq_map,show List.finRange _ = pre++i::tail from split,List.map_append,List.sum_append]
    omega
  have scale := Nat.mul_le_mul_right p.cells le
  apply step i _ v D prior.fanData keep tmp
  · intro k
    obtain ⟨l,r⟩ := prior.words k
    simp only [l,r,cleanupWeight,List.length_nil,List.length_ofFn,Nat.mul_zero,Nat.zero_add,cells]
    have pos : 0 < p.cells := by have := p.remainderSetup_le 1; omega
    have enough := Nat.mul_le_mul_right p.cells (show 6 ≤ limit by omega)
    omega
  · exact { ready with payload := ready.payload.trans scale,
                       exterior := fun k hk off => (ready.exterior k hk off).trans scale }

end IntegerMultBounds.MathlibTM2.M6.BitNode
