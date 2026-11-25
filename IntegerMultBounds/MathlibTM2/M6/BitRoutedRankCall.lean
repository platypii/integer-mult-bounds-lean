module

public import IntegerMultBounds.MathlibTM2.M6.BitBasisRankCall
public import IntegerMultBounds.MathlibTM2.M6.BitParentRankCall
public import IntegerMultBounds.MathlibTM2.M6.BitParentDigitPacking

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback RecursiveInterchangeLayout
open Shared50ModularControl (prime)
open Certificates.PR589 Certificates.PR589.Nine

/-- The occurrence selected on the physical parent is the same rank lane
seen by the interval proof over 64 radix digits, including the spectator copies. -/
theorem scheduledRankLane (parent : Descriptor) (i : Fin nodeChildren5.length) (copies : ℕ) :
    let v := role parent 142080
    let w := parent.width/64
    let atom := {v with width := 64, afterD := v.afterD*copies}
    let lane := scheduledChild prime parent i
    headerView atom 0 0 w (.rank (occurrenceRank i)) = {lane with afterD := lane.afterD*copies} := by
  intro v w atom lane
  dsimp only [lane]
  rw [← rankView_scheduledChild]
  rfl

private theorem routedPayloadCast {T m n : ℕ} (h : m = n) (slot : Fin T) (x : Fin n → ZMod 2)
    (S : Stacks T prime) : RecordPayload slot (fun _ => blank) 0 (fun i => x (i.cast h)) S ↔
      RecordPayload slot (fun _ => blank) 0 x S := by subst n; rfl

/-- Compile the digit passes and the cutoff dispatcher into one call on the
parent's payload. Only the selected active child needs a recursive execution. -/
theorem routedRankCall [M8.Machine.Net] {Config U : Type} {Q : ℕ}
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (parent : Config → Descriptor) (digits cutoff budget : Config → ℕ) (L : ℕ)
    (aligned : ∀ c, 64 ∣ (parent c).width) (live : ∀ c, 0 < volume prime (role (parent c) 142080))
    (pos : ∀ c, 0 < (parent c).width) (size : ∀ c, (parent c).width.size ≤ digits c)
    (limit : ∀ c, cutoff c < 2^digits c) (length : ∀ c, digits c ≤ L*volume prime (role (parent c) 142080)) :
    let v := fun c => role (parent c) 142080
    let w := fun c => (parent c).width/64
    let width : ∀ c, (v c).width = 64*w c := fun c => (Nat.mul_div_cancel' (aligned c)).symm
    let cut := fun c => binSyms (digits c) (cutoff c)
    let wide := fun d : Descriptor => {d with afterD := d.afterD*142080}
    let V := fun c => volume prime (wide (v c))
    let labels := Option (Empty ⊕ Empty)
    ∃ (C : ℝ) (atomRate leafRate A B : ℕ)
      (atom : labels → Pr labels (72+A) Q prime U) (leaf : labels → Pr labels (72+B) Q prime U),
    0 ≤ C ∧ ∀ {P : Type} {M : ℕ} (table : P → Pr P (72+M) Q prime U) (entry root : P)
      (pa : Fin (72+A) ↪ Fin (72+M)) (pb : Fin (72+B) ↪ Fin (72+M)) (la lb : labels → P),
    (∀ f, table (la f) = embProg pa la (atom f)) → (∀ f, table (lb f) = embProg pb lb (leaf f)) →
    (∀ j : Fin 72, pa (j.castAdd A) = j.castAdd M) → (∀ j : Fin 72, pb (j.castAdd B) = j.castAdd M) →
    table root = cutoffProgram (table entry) (table (lb none)) →
    ∀ (i : Fin nodeChildren5.length) (edge : ℕ × ℕ) (checked : Geometry.Moves.CheckedPair edge)
      (positive : 0 < (occurrenceRank i).val) (rankEdge : (occurrenceRank i).val = Geometry.moveRank edge.1 edge.2),
    let r := occurrenceRank i
    let lo := min (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let hi := max (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let route := (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs ++
      ((phasePackSchedule lo hi).flatMap adjacentDigitPairs).reverse
    let lane := fun c => scheduledChild prime (parent c) i
    let span : ∀ c, volume prime (wide (lane c)) = V c := fun c => by
      have h := rankView_volume (v c) 0 0 (w c) (width c) (occurrenceRank i)
      rw [rankView_scheduledChild] at h
      have vol (d : Descriptor) : volume prime (wide d) = volume prime d*142080 := by
        simp only [wide,volume,Nat.mul_assoc]
      change volume prime (wide (lane c)) = volume prime (wide (v c))
      rw [vol,vol]
      exact congrArg (· * 142080) h
    let bank := Fin.natAddEmb 29 (m := 72+M)
    let slot := bank ((24 : Fin 72).castAdd M)
    let host := fun p => embProg bank id (table p)
    let act := fun c (x : Fin (V c) → ZMod 2) ij (j : Fin (V c)) =>
      let d := headerView (v c) 0 0 (w c) (.digits ij)
      let eqn := wideDigitVolume (v c) (w c) (width c) ij 142080
      Shared50RecursiveNodeRows.transpose (one_dvd (wide d).rows) (fun k => x (k.cast eqn)) (j.cast eqn.symm)
    ∃ rate code, ∀ c,
      (cutoff c < (lane c).width → IntervalWorkerExec table entry (lane c) 0 0 (budget c) (cut c)) →
      ∀ x u S, RecordPayload slot (fun _ => blank) 0 x S →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed M (v c) (cut c)).L j ∧ S.R j = (parentOwnerSeed M (v c) (cut c)).R j) →
      let cells := volume prime (v c)
      let price := if cutoff c < (lane c).width then budget c else leafRate*(lane c).width*(cells*142080)
      let atomCost := ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(cells*142080 : ℕ)⌋₊
      let unpacked := route.reverse.foldl (act c) x
      let changed := fun j => Shared50RecursiveNodeRows.transpose (one_dvd (wide (lane c)).rows)
        (fun k => unpacked (k.cast (span c))) (j.cast (span c).symm)
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*cells+2*(route.length*(atomCost+atomRate*cells+16*(cut c).length)+1)+
          (28*digits c+35+price)) ∧
        RecordPayload slot (fun _ => blank) 0 (route.foldl (act c) changed) F ∧
        parentRead (w := w c) {(wide (v c)) with width := 64} (Swap.Shear.run (intervalSwaps lo hi))
          x (route.foldl (act c) changed) ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j := by
  intro v w width cut wide V labels
  obtain ⟨C,atomRate,A,atom,nonneg,compile⟩ := withParentDigitPacking (U := U) capacity mergeCap v w width live
    (fun c => Nat.div_pos (Nat.le_of_dvd (pos c) (aligned c)) (by decide)) cut L
    (fun c => by simpa only [cut,length_binSyms] using length c)
  obtain ⟨leafRate,B,leaf,dispatch⟩ := parentRankCall (Config := Config) (U := U) capacity mergeCap L
  refine ⟨C,atomRate,leafRate,A,B,atom,leaf,nonneg,?_⟩
  intro P M table entry root pa pb la lb ha hb fa fb installed i edge checked positive rankEdge r lo hi route lane span bank slot host act
  obtain ⟨rp,unpack,pack,wrap⟩ := compile pa la table ha fa route
  obtain ⟨rc,child,run⟩ := dispatch table entry root pb lb hb fb installed i parent digits cutoff budget aligned live pos size limit length
  let bill := fun c => rc*volume prime (v c)+(28*digits c+35+
    (if cutoff c < (lane c).width then budget c else leafRate*(lane c).width*(volume prime (v c)*142080)))
  let swap := fun c (x : Fin (V c) → ZMod 2) (j : Fin (V c)) =>
    Shared50RecursiveNodeRows.transpose (one_dvd (wide (lane c)).rows) (fun k => x (k.cast (span c))) (j.cast (span c).symm)
  refine ⟨rp+rc,(unpack.seq child).seq pack,?_⟩
  intro c recurse x u S stored seed cells price atomCost unpacked changed
  obtain ⟨z,F,n,exec,user,paid,out,frame⟩ := wrap child bill swap c (by
    intro y a D payload ready
    obtain ⟨b,E,k,step,ub,cost,result,off⟩ := run c recurse _ a D ((routedPayloadCast (span c) slot y D).mpr payload) ready
    exact ⟨b,E,k,step,ub,cost,(routedPayloadCast (span c).symm slot _ E).mpr result,off⟩) x u S stored seed
  refine ⟨z,F,n,exec,user,?_,out,?_,frame⟩
  let routing := 2*(route.length*(atomCost+atomRate*cells+16*(cut c).length)+1)
  change CleanupBound S F n (rp*cells+routing+(rc*cells+(28*digits c+35+price))) at paid
  change CleanupBound S F n ((rp+rc)*cells+routing+(28*digits c+35+price))
  rw [Nat.add_mul]
  convert paid using 1; omega

  let d := {(wide (v c)) with width := 64}
  let views := fun ij => wide (headerView (v c) 0 0 (w c) (.digits ij))
  have laneEq := (scheduledRankLane (parent c) i 142080).symm
  have viewsEq : views = (fun ij : Fin 64 × Fin 64 =>
      {(RecursiveInterchangeLayout.child (prime^(w c)) 1 1 d ij.1 ij.2) with width := w c}) := by
    funext ij
    exact (digitPairView_widen (v c) 0 0 (w c) 142080 ij).symm
  intro a row before mid post idle s
  exact phaseRankInterval_read edge checked r positive rankEdge d rfl (w c) _ laneEq (span c)
    views viewsEq (fun ij => wideDigitVolume (v c) (w c) (width c) ij 142080)
    a row before mid post idle x s

end IntegerMultBounds.MathlibTM2.M6.BitNode
