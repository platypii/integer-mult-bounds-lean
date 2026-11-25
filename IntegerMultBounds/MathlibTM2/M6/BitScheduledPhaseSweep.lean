module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledPhaseMove
public import IntegerMultBounds.MathlibTM2.M6.BitPhaseOwnerBanks
public import IntegerMultBounds.MathlibTM2.M6.BitScalarMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- The paid MOVE subsequence on either side of COPY, with one recursive
charge for each occurrence and independent private tapes for each worker. -/
theorem scheduledPhaseSweep [M8.Machine.Net] {Config U : Type} :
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
    ∀ (stage : Fin 9) (run : Fin 32 × Fin 5) (afterCopy : Bool),
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    let index := selectedPhaseIndex afterCopy
    let edge := fun j : J => (Geometry.Moves.phaseEdges.filter positiveMove)[(index j).val]
    let child := fun j : J => phaseChildPositions.choose (stage,run,index j)
    let target := fun j : J => ownerTape stage run.1 run.2 (paidRegister (index j).val)
    ∃ (H : ℕ) (fan : Fin 142081 ↪ Fin H) (body : J × P → Pr (J × P) H Q prime U)
      (code : Pr (J × P) H Q prime U) (routing basis : J → ℕ),
    ∀ c, let lane := fun j => scheduledChild prime (parent c) (child j)
         let d := {(wide (v c)) with width := 64}
         let N := volume (prime^(w c)) d
         let cells := volume prime (v c)
         let atomCost := ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(cells*142080 : ℕ)⌋₊
         let price := fun j =>
           let r := (occurrenceRank (child j)).val
           let lo := min (Geometry.Dimensions.value (edge j).1) (Geometry.Dimensions.value (edge j).2)
           let hi := max (Geometry.Dimensions.value (edge j).1) (Geometry.Dimensions.value (edge j).2)
           let route := (goodChildPackSchedule r (64-r)).flatMap adjacentDigitPairs ++
             ((phasePackSchedule lo hi).flatMap adjacentDigitPairs).reverse
           let fee := if cutoff c < (lane j).width then budget c (child j) else leafRate*(lane j).width*(cells*142080)
           routing j*cells+2*(route.length*(atomCost+atomRate*cells+16*(cut c).length)+1)+
             (28*digits c+35+fee)+basis j*N+31
         let bits := fun x : Fin N → ZMod 2 => List.ofFn (fun l => SparseRoleCircuit.encode (a := prime) (x l))
         (∀ j, cutoff c < (lane j).width → IntervalWorkerExec table entry (lane j) 0 0 (budget c (child j)) (cut c)) →
         ∀ x : Fin 142081 → Fin N → ZMod 2, ∃ S : Stacks H prime,
           (∀ l, S.L (fan l) = [] ∧ S.R (fan l) = bits (x l)) ∧
           ∀ u, ∃ y z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
             CleanupBound S F n ((List.ofFn price).sum+1) ∧
             (∀ l, F.L (fan l) = [] ∧ F.R (fan l) = bits (y l)) ∧
             (List.finRange _).foldr (fun (j : J) tail (a : Fin 142081 → Fin N → ZMod 2) => ∃ word,
               parentRead d (AffineFieldProgram.run (selectedWord (w c) (edge j))) (a (target j)) word ∧
               tail (Function.update a (target j) word)) (fun a => a = y) x := by
  classical
  obtain ⟨states,compile⟩ := scheduledPhaseMove (Config := Config) (U := U)
  refine ⟨states,?_⟩
  intro Q enough capacity mergeCap parent digits cutoff budget L aligned live pos size limit length v w width cut wide V labels
  obtain ⟨C,atomRate,leafRate,A,B,atom,leaf,positive,install⟩ := compile enough capacity mergeCap
    parent digits cutoff budget L aligned live pos size limit length
  refine ⟨C,atomRate,leafRate,A,B,atom,leaf,positive,?_⟩
  intro P M table entry root pa pb la lb ha hb fa fb installed stage run afterCopy J index edge child target
  have localMove (j : J) := install table entry root pa pb la lb ha hb fa fb installed stage run (index j)
  choose tapes ports routing basis move perform using localMove
  let front := Fin.natAddEmb 29 (m := 72+M)
  let src := fun j => ports j (front ((24 : Fin 72).castAdd M))
  let localTable := fun j (p : P) => embProg (ports j) id (embProg front id (table p))
  obtain ⟨H,fan,bank,shared,apart,prepare⟩ := phaseOwnerBanks tapes src target
  let body := fun p : J × P => embProg (bank p.1) (Prod.mk p.1) (localTable p.1 p.2)
  let code := (List.finRange _).foldr (fun j tail => (embProg (bank j) (Prod.mk j) (move j)).seq tail) (.act .done)
  refine ⟨H,fan,body,code,routing,basis,?_⟩
  intro c lane d N cells atomCost price bits recurse x
  have call (j : J) := perform j c (recurse j)
  choose seed left right step using call
  let X : Stacks 142081 prime := ⟨[],[],fun _ => [],fun l => bits (x l)⟩
  obtain ⟨S,view,privateSeed⟩ := prepare X seed
  have words l : S.L (fan l) = [] ∧ S.R (fan l) = bits (x l) :=
    ⟨congrArg (fun D : Stacks 142081 prime => D.L l) view,congrArg (fun D : Stacks 142081 prime => D.R l) view⟩
  refine ⟨S,words,?_⟩
  intro u
  let effect := fun j => parentRead d (AffineFieldProgram.run (selectedWord (w c) (edge j))) (V := N)
  obtain ⟨y,z,F,n,exec,user,cost,done,trace⟩ := phaseOwnerSequence tapes src target fan bank shared apart localTable move
    seed left price effect step (List.finRange _) x u S ⟨words,privateSeed⟩
  exact ⟨y,z,F,n,exec,user,by simpa only [List.ofFn_eq_map] using cost,done.1,trace⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
