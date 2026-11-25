module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledPhaseMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- Execute the selected affine edge with its scheduled child, including the
cutoff test, both digit routes, both basis passes and the compact return. -/
theorem scheduledPhaseMove [M8.Machine.Net] {Config U : Type} :
    ∃ basisCapacity, ∀ {Q : ℕ}, basisCapacity ≤ Q → ∀
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (parent : Config → Descriptor) (digits cutoff : Config → ℕ) (budget : Config → Fin nodeChildren5.length → ℕ) (L : ℕ)
    (aligned : ∀ c, 64 ∣ (parent c).width) (live : ∀ c, 0 < volume prime (role (parent c) 142080))
    (pos : ∀ c, 0 < (parent c).width) (size : ∀ c, (parent c).width.size ≤ digits c)
    (limit : ∀ c, cutoff c < 2^digits c) (length : ∀ c, digits c ≤ L*volume prime (role (parent c) 142080)),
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
    ∀ (stage : Fin 9) (run : Fin 32 × Fin 5) (j : Fin (Geometry.Moves.phaseEdges.filter positiveMove).length),
    let edge := (Geometry.Moves.phaseEdges.filter positiveMove)[j.val]
    let i := phaseChildPositions.choose (stage,run,j)
    let r := occurrenceRank i
    let lo := min (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let hi := max (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let route := (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs ++
      ((phasePackSchedule lo hi).flatMap adjacentDigitPairs).reverse
    let lane := fun c => scheduledChild prime (parent c) i
    let bank := Fin.natAddEmb 29 (m := 72+M)
    let slot := bank ((24 : Fin 72).castAdd M)
    let host := fun p => embProg bank id (table p)
    ∃ (H : ℕ) (ports : Fin (29+(72+M)) ↪ Fin H) (routingRate basisRate : ℕ) (code : Pr P H Q prime U),
      let owner := ports slot
      let body := fun p => embProg ports id (host p)
      ∀ c,
      let d := {(wide (v c)) with width := 64}
      let radix := prime^(w c)
      let N := volume radix d
      let cells := volume prime (v c)
      let child := if cutoff c < (lane c).width then budget c i else leafRate*(lane c).width*(cells*142080)
      let atomCost := ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(cells*142080 : ℕ)⌋₊
      let price := routingRate*cells+2*(route.length*(atomCost+atomRate*cells+16*(cut c).length)+1)+
        (28*digits c+35+child)
      let bits := fun f : Fin N → ZMod 2 => List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (f k))
      ∃ prepared : Stacks H prime, prepared.L owner = [] ∧ prepared.R owner = [] ∧
      ((cutoff c < (lane c).width → IntervalWorkerExec table entry (lane c) 0 0 (budget c i) (cut c)) →
      ∀ x u (S : Stacks H prime), S.L = prepared.L → S.R = Function.update prepared.R owner (bits x) →
      ∃ y z F n, parentRead d (AffineFieldProgram.run (selectedWord (w c) edge)) x y ∧
          Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n (price+basisRate*N+31) ∧
          F.L = S.L ∧ F.R = Function.update S.R owner (bits y)) := by
  classical
  let edges := Geometry.Moves.phaseEdges.filter positiveMove
  let selected (j : Fin edges.length) := edges[j.val]
  have cert (j : Fin edges.length) : Geometry.Moves.CheckedPair (selected j) :=
    Geometry.Moves.phase_checked _ (List.mem_filter.mp (List.getElem_mem (l := edges) j.isLt)).1
  let cap (j : Fin edges.length) := (installedPhaseMove (selected j) (cert j)).choose
  refine ⟨Finset.univ.sup cap,?_⟩
  intro Q enough capacity mergeCap parent digits cutoff budget L aligned live pos size limit length
    v w width cut wide V labels
  obtain ⟨C,atomRate,leafRate,A,B,atom,leaf,nonneg,compile⟩ := routedRankCall (U := U)
    capacity mergeCap (fun c : Config × Fin nodeChildren5.length => parent c.1)
    (fun c => digits c.1) (fun c => cutoff c.1) (fun c => budget c.1 c.2) L
    (fun c => aligned c.1) (fun c => live c.1) (fun c => pos c.1) (fun c => size c.1)
    (fun c => limit c.1) (fun c => length c.1)
  refine ⟨C,atomRate,leafRate,A,B,atom,leaf,nonneg,?_⟩
  intro P M table entry root pa pb la lb ha hb fa fb installed stage run j edge i r lo hi route lane bank slot host
  have rankEdge : (occurrenceRank i).val = Geometry.moveRank edge.1 edge.2 := (phaseChildPositions.choose_spec stage run j).1
  have mem := List.mem_filter.mp (List.getElem_mem (l := edges) j.isLt)
  have paid : 0 < Geometry.moveRank edge.1 edge.2 := Nat.pos_of_ne_zero (bne_iff_ne.mp mem.2)
  have positive := rankEdge.symm ▸ paid
  obtain ⟨routingRate,middle,routeRun⟩ := compile table entry root pa pb la lb ha hb fa fb installed
    i edge (cert j) positive rankEdge
  obtain ⟨H,owner,ports,shared,install⟩ := (installedPhaseMove edge (cert j)).choose_spec slot
  subst owner
  obtain ⟨basisRate,code,execute⟩ := install ((Finset.le_sup (f := cap) (Finset.mem_univ j)).trans enough) host middle
  refine ⟨H,ports,routingRate,basisRate,code,?_⟩
  intro owner body c d radix N cells child atomCost price bits
  obtain ⟨prepared,left,right,perform⟩ := execute d rfl (w c) (V c) price (parentRadixVolume (wide (v c)) (w c) (width c))
    (parentOwnerSeed M (v c) (cut c)) (by
    have h : 0 < volume prime (v c) := live c
    have between : 0 < (v c).between := Nat.pos_of_ne_zero (fun zero => by simpa [volume,zero] using h)
    have afterD : 0 < (v c).afterD := Nat.pos_of_ne_zero (fun zero => by simpa [volume,zero] using h)
    dsimp only [d,wide]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) between)
      (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)) (Nat.mul_pos afterD (by decide)))
  refine ⟨prepared,left,right,?_⟩
  intro recurse x u S hl hr
  obtain ⟨y,z,F,n,read,exec,user,time,fl,fr⟩ := perform (by
    intro word u S payload ready
    obtain ⟨z,F,n,ran,user,cost,out,read,off⟩ := routeRun body ports id (fun _ => rfl)
      (c,i) recurse word u S payload ready
    exact ⟨_,z,F,n,read,ran,user,cost,out,off⟩) x u S hl hr
  refine ⟨y,z,F,n,read,exec,user,?_,fl,fr⟩
  have lengthEq (k : Fin H) : (F.R k).length = (S.R k).length := by
    rw [fr]
    by_cases eq : k = owner
    · subst k
      rw [Function.update_self,hr,Function.update_self]
      simp [bits,N,radix]
    · rw [Function.update_of_ne eq]
  intro tapes _
  simpa only [tapeCharge,fl,lengthEq,Nat.add_comm _ (price+basisRate*N+31)] using
    Nat.add_le_add_right time (tapeCharge (fun l r => 4*l.length+2*r.length+4) tapes S)

end IntegerMultBounds.MathlibTM2.M6.BitNode
