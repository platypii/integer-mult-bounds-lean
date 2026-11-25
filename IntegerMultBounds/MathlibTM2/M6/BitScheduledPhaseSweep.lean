module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledPhaseMove
public import IntegerMultBounds.MathlibTM2.M6.BitPhaseOwnerBanks
public import IntegerMultBounds.MathlibTM2.M6.BitPackedScalarBlock

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- The scalar gates and paid MOVEs on either side of COPY, with one recursive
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
    let layout : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage run.1 run.2,ownerTape_injective ..⟩
    let target := fun j : J => layout (paidRegister (index j).val)
    ∃ (H : ℕ) (fan : Fin (142081+2) ↪ Fin H) (body : J × P → Pr (J × P) H Q prime U)
      (code : Pr (J × P) H Q prime U) (routing basis : J → ℕ) (scalarRate : ℕ),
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
         ∃ prepared : Stacks H prime,
         (∀ j, cutoff c < (lane j).width → IntervalWorkerExec table entry (lane j) 0 0 (budget c (child j)) (cut c)) →
         ∀ (x : Fin 142081 → Fin N → ZMod 2) u (S : Stacks H prime),
           HelperFan fan x S → (∀ l, S.L (fan (l.castAdd 2)) = [] ∧ S.R (fan (l.castAdd 2)) = bits (x l)) → PrivateTapes fan prepared S →
           ∃ y z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
             CleanupBound S F n (scalarRate*N+(List.ofFn price).sum) ∧
             HelperFan fan y F ∧ (∀ l, F.L (fan (l.castAdd 2)) = [] ∧ F.R (fan (l.castAdd 2)) = bits (y l)) ∧ PrivateTapes fan S F ∧
             (List.finRange _).foldr (fun (j : J) tail (a : Fin 142081 → Fin N → ZMod 2) =>
               let b := (selectedPhaseSchedule afterCopy).1[j.val].1.foldl (scalarOwnerEffect layout) a
               ∃ word, parentRead d (AffineFieldProgram.run (selectedWord (w c) (edge j))) (b (target j)) word ∧
               tail (Function.update b (target j) word)) (fun a => (selectedPhaseSchedule afterCopy).2.foldl (scalarOwnerEffect layout) a = y) x := by
  classical
  obtain ⟨states,compile⟩ := scheduledPhaseMove (Config := Config) (U := U)
  let scalar (i : (Fin 9 × (Fin 32 × Fin 5)) × Bool) := packedScalarPhase
    (k := 142081) ⟨ownerTape i.1.1 i.1.2.1 i.1.2.2,ownerTape_injective ..⟩ i.2
  let cap := Finset.univ.sup (fun i => (scalar i).choose)
  refine ⟨max states cap,?_⟩
  intro Q enough capacity mergeCap parent digits cutoff budget L aligned live pos size limit length v w width cut wide V labels
  obtain ⟨C,atomRate,leafRate,A,B,atom,leaf,positive,install⟩ := compile ((le_max_left ..).trans enough) capacity mergeCap
    parent digits cutoff budget L aligned live pos size limit length
  refine ⟨C,atomRate,leafRate,A,B,atom,leaf,positive,?_⟩
  intro P M table entry root pa pb la lb ha hb fa fb installed stage run afterCopy J index edge child layout target
  have localMove (j : J) := install table entry root pa pb la lb ha hb fa fb installed stage run (index j)
  choose tapes ports routing basis move perform using localMove
  let front := Fin.natAddEmb 29 (m := 72+M)
  let src := fun j => ports j (front ((24 : Fin 72).castAdd M))
  let localTable := fun j (p : P) => embProg (ports j) id (embProg front id (table p))
  let dst := fun j : J => ((target j).castAdd 2).castAdd 2
  obtain ⟨H,all,bank,shared,apart,prepare⟩ := phaseOwnerBanks tapes src dst
  let fan := (Fin.castAddEmb 2).trans all
  let tmp := all ((0 : Fin 2).natAdd (142081+2))
  let buf := all ((1 : Fin 2).natAdd (142081+2))
  have diff (i : Fin (142081+2)) (h : Fin 2) : fan i ≠ all (h.natAdd (142081+2)) := by
    apply all.injective.ne
    change i.castAdd 2 ≠ h.natAdd (142081+2)
    intro eq
    have bad := congrArg Fin.val eq
    simp only [Fin.val_castAdd,Fin.val_natAdd] at bad
    omega
  let body := fun p : J × P => embProg (bank p.1) (Prod.mk p.1) (localTable p.1 p.2)
  let si := ((stage,run),afterCopy)
  have fits : (scalar si).choose ≤ Q := (Finset.le_sup (f := fun i => (scalar i).choose)
    (Finset.mem_univ si)).trans ((le_max_right states cap).trans enough)
  obtain ⟨code,scalarRate,execute⟩ := (scalar si).choose_spec fits fan body tmp buf (fun i => diff i 0)
    (fun i => diff i 1) (all.injective.ne (by decide)) (fun j => embProg (bank j) (Prod.mk j) (move j))
  refine ⟨H,fan,body,code,routing,basis,scalarRate,?_⟩
  intro c lane d N cells atomCost price bits
  have call (j : J) := perform j c
  choose seed left right step using call
  let blankBank : Stacks (142081+2+2) prime := ⟨[],[],fun _ => [],fun _ => []⟩
  obtain ⟨prepared,view,seedAt⟩ := prepare blankBank seed
  refine ⟨prepared,?_⟩
  intro recurse x u S represented words clean
  have npos : 0 < N := by
    have sizeEq := parentRadixVolume (wide (v c)) (w c) (width c)
    change 0 < volume (prime^(w c)) {(wide (v c)) with width := 64}
    rw [sizeEq]
    have vol : volume prime (wide (v c)) = volume prime (v c)*142080 := by simp only [wide,volume,Nat.mul_assoc]
    rw [vol]
    exact Nat.mul_pos (live c) (by decide)
  let effect := fun j => parentRead d (AffineFieldProgram.run (selectedWord (w c) (edge j))) (V := N)
  obtain ⟨y,z,F,n,exec,user,cost,done,privateF,trace⟩ := execute npos price effect prepared
    (congrArg (fun D : Stacks (142081+2+2) prime => D.L ((0 : Fin 2).natAdd (142081+2))) view)
    (congrArg (fun D : Stacks (142081+2+2) prime => D.R ((0 : Fin 2).natAdd (142081+2))) view)
    (congrArg (fun D : Stacks (142081+2+2) prime => D.R ((1 : Fin 2).natAdd (142081+2))) view) (by
      intro j data a D packed ready
      obtain ⟨word,b,E,m,call,user,bill,read,updated,off⟩ := placedPhaseOwner fan (bank j) (target j) (src j)
        (shared j) (localTable j) body (Prod.mk j) (fun _ => rfl) (move j) (price j) (effect j)
        (seed j) (left j) (step j (recurse j)) data a D packed (by
          intro l ne
          have h := ready _ (fun i => apart j l ne (i.castAdd 2))
          exact ⟨h.1.trans (seedAt j l ne).1,h.2.trans (seedAt j l ne).2⟩)
      exact ⟨word,b,E,m,call,user,bill,read,updated,fun l h =>
        ⟨(off l (h _).symm).1.trans (ready l h).1,(off l (h _).symm).2.trans (ready l h).2⟩⟩)
    x u S ⟨represented,words⟩ clean
  exact ⟨y,z,F,n,exec,user,by simpa only [List.ofFn_eq_map] using cost,done.1,done.2,fun l h =>
    ⟨(privateF l h).1.trans (clean l h).1.symm,(privateF l h).2.trans (clean l h).2.symm⟩,trace⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
