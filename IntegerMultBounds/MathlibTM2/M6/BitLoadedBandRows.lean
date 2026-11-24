module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandSupplier

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Initialize the band worker on a private bank. The executable placement
reads live caller rows and uses the initialized tapes for every other port. -/
theorem loadedBandRows {Config P A U : Type} {N T Q : ℕ}
    (input : Config → CutoffNodeInput) (body : P → Pr P N Q prime U) (worker : Pr P N Q prime U)
    (src dst : Fin (142081+2) ↪ Fin N) (seed : Config → Stacks N prime) (price : Config → ℕ)
    (loader : LoadsPackedSeed (nodeSeedWords ∘ input) (CutoffNodeInput.cells ∘ input) seed)
    (execute : ∀ x, let c := input x
      PackedPieceHandoffWithCharge cleanupWeight c.cells (packedChildOutput (c.w+1) c.cells)
        body worker src dst (seed x) (price x)) :
    ∃ rate : ℕ, ∀ (fan : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T),
    let bank := Fin.natAddEmb T (m := N)
    let headers := fun i => (fields i).castAdd N
    ∃ place : Fin N ↪ Fin (T+N), (∀ i, place (src i) = (fan i).castAdd N) ∧
      ∀ (host : A → Pr A (T+N) Q prime U) (label : P → A),
      (∀ f, host (label f) = embProg place label (body f)) →
      ∃ code, ∀ x, let c := input x
      ∀ data u S, ParentStageWords (fun i => place (src (i.castAdd 2))) (src.trans place) c.cells data S →
      (∀ j, S.R (headers j) = nodeSeedWords c j) →
      (∀ j, S.L (bank j) = [] ∧ S.R (bank j) = []) →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*c.cells+price x) ∧ ∃ y,
          ParentStageWords (fun i => place (dst (i.castAdd 2))) (dst.trans place) c.cells y F ∧
          packedChildOutput (c.w+1) c.cells data y := by
  obtain ⟨rate,build⟩ := loader
  refine ⟨rate,?_⟩
  intro fan fields bank headers
  obtain ⟨place,shared,privateAt⟩ := adjacentStagePlacement fan src
  refine ⟨place,shared,?_⟩
  intro host label installed
  have separate (j : Fin N) (k : Fin T) : bank j ≠ k.castAdd N := by
    intro eq
    have h := congrArg Fin.val eq
    change T+j.val = k.val at h
    omega
  have apart j k := separate j (fields k)
  have live j i : bank j ≠ place (src i) := (shared i) ▸ separate j (fan i)
  obtain ⟨load,prepare⟩ := build host bank headers apart
  refine ⟨load.seq (embProg place label worker),?_⟩
  intro x c data u S rows words blank
  obtain ⟨v,D,t,init,user,paid,stock,frame⟩ := prepare x u S words blank
  have kept i := frame (place (src i)) (fun j => live j i)
  have ready : ParentStageWords (fun i => src (i.castAdd 2)) src c.cells data (embStk place D) := by
    refine ⟨fun i => (kept _).1.trans (rows.left i),fun i => (kept _).2.trans (rows.right i),?_⟩
    intro i z
    change _ = readAt _ (D.L (place (src _))) (D.R (place (src _))) _
    rw [(kept _).1,(kept _).2]
    exact rows.controls i z
  obtain ⟨w,G,n,y,run,cost,same,out,action⟩ := execute x data (embDn place v) (embStk place D) ready
    (fun j off => by change D.L (place j) = _ ∧ D.R (place j) = _; rw [privateAt j off]; exact stock j)
  obtain ⟨z,F,lifted,_,zu,view,rest⟩ := exec_emb place.injective installed run v rfl D rfl
  rw [← view] at cost out
  have bill : CleanupBound D F n (price x) := placedCleanup_cost_le place D F cleanupWeight _ _ rest cost
  exact ⟨z,F,_,init.seq lifted,zu.trans (same.trans user),paid.seq bill,y,⟨out.left,out.right,out.controls⟩,action⟩

/-- The concrete band branch initializes its own private suffix on the caller's
tapes, then executes the packed transpose on the live row bank. -/
theorem initializedRecursiveBand {Config A U : Type} {T : ℕ} (input : Config → CutoffNodeInput)
    (blocks : Config → ℕ) (positive : ∀ x, (input x).root.Positive)
    (rows : ∀ x, 142080^((input x).depth+1) ∣ (input x).root.rows)
    (label : ∀ x, (input x).root.beforeH = blocks x*prime^(64*(input x).root.width))
    (active : ∀ x, (input x).cutoff < (input x).node.width)
    (band : ∀ x, 49*((input x).w+1) ≤ 64*(input x).cutoff) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (body : P → Pr P N Q prime U) (src dst : Fin (142081+2) ↪ Fin N) (D R : ℝ) (rate : ℕ), ∀ (fan : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T),
    let bank := Fin.natAddEmb T (m := N)
    let headers := fun i => (fields i).castAdd N
    ∃ place : Fin N ↪ Fin (T+N), (∀ i, place (src i) = (fan i).castAdd N) ∧
      ∀ (host : A → Pr A (T+N) Q prime U) (label : P → A),
      (∀ f, host (label f) = embProg place label (body f)) →
      ∃ code, ∀ x, let c := input x
      ∀ data u S, ParentStageWords (fun i => place (src (i.castAdd 2))) (src.trans place) c.cells data S →
      (∀ j, S.R (headers j) = nodeSeedWords c j) →
      (∀ j, S.L (bank j) = [] ∧ S.R (bank j) = []) →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*c.cells+(cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node+10*c.cells.size+22)) ∧ ∃ y,
          ParentStageWords (fun i => place (dst (i.castAdd 2))) (dst.trans place) c.cells y F ∧
          packedChildOutput (c.w+1) c.cells data y := by
  obtain ⟨q,build⟩ := recursiveBandPackedRows U input blocks positive rows label active band
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,body,code,src,dst,seed,D,R,load,run⟩ := build room
  exact ⟨N,P,body,src,dst,D,R,loadedBandRows input body code src dst seed _ load run⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
