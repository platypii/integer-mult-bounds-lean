module

public import IntegerMultBounds.MathlibTM2.M6.BitIdleWorkspace
public import IntegerMultBounds.MathlibTM2.M6.BitChildDirectoryBill

/-! Assemble the recursive remainder directly on the parent owner words. -/
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host M8.RevMachine
open Shared50ModularControl (prime)

abbrev PackedWindowHandoff (U : Type) (Q V : ℕ)
    (effect : (Fin 142081 → Fin V → ZMod 2) → (Fin 142081 → Fin V → ZMod 2) → Prop)
    (price : ℕ) :=
  ∃ (P : Type) (T : ℕ) (body : P → Pr P T Q prime U), ∃ code src dst prepared,
    PackedPieceHandoff V effect body code src dst prepared price

abbrev PackedWindowHandoffWithCharge (U : Type) (Q V : ℕ)
    (effect : (Fin 142081 → Fin V → ZMod 2) → (Fin 142081 → Fin V → ZMod 2) → Prop)
    (price : ℕ) :=
  ∃ (P : Type) (T : ℕ) (body : P → Pr P T Q prime U), ∃ code src dst prepared,
    PackedPieceHandoffWithCharge cleanupWeight V effect body code src dst prepared price

-- The earlier charted window is available at 1e40f4d0.
open Certificates.PR589 Certificates.PR589.Nine Cover
open RecursiveInterchangeLayout

theorem sumIndexed {α : Type} (xs : List α) (index : α → Fin xs.length)
    (atIndex : ∀ j : Fin xs.length, index xs[j.val] = j) (price : Fin xs.length → ℕ) :
    (xs.map (fun x => price (index x))).sum = ∑ j, price j := by
  conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,atIndex]

/-- Compile the physical remainder once from its single-owner workers. At
each runtime width the budget follows the actual idle directory indices. -/
theorem uniformIdleWordHandoff {U : Type} {Q : ℕ} (i : Fin 9)
    (reserve : (Fin 2 → List (Fin (prime+4))) → (Fin 2 → List (Fin (prime+4))) → ℕ) :
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∀ (T : Job → ℕ) (P : Job → Type) (slot : ∀ k, Fin (T k))
      (inner : ∀ k, P k → Pr (P k) (T k) Q prime U) (code : ∀ k, Pr (P k) (T k) Q prime U),
    ∃ (H : ℕ) (host : (Σ k, P k) → Pr (Σ k, P k) H Q prime U) (worker : Pr (Σ k, P k) H Q prime U)
      (src dst : Fin (142081+2) ↪ Fin H) (origin : Fin H → Option (Σ k, Fin (T k))),
    (∃ a b, a ≠ b ∧ origin a = none ∧ origin b = none) ∧
    ∀ (V : ℕ) (childRead : Job → (Fin V → ZMod 2) → (Fin V → ZMod 2) → Prop),
      ∀ (seed : ∀ k, Stacks (T k) prime) (budget : Fin nodeChildren5.length → ℕ),
      (∀ k (word : Fin V → ZMod 2) v (D : Stacks (T k) prime), D.L (slot k) = [] →
        D.R (slot k) = List.ofFn (fun j => SparseRoleCircuit.encode (word j)) →
        (∀ j, j ≠ slot k → D.L j = (seed k).L j ∧ D.R j = (seed k).R j) →
        ∃ z F n y, Exec (inner k) (code k) (mk v D) n (mk z F) ∧
          (∀ js : List _, js.Nodup → n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+
            budget (idleDirectoryIndex (i,idleCopyIndex k))) ∧ z.user = v.user ∧
          Fallback.RecordPayload (slot k) (fun _ => blank) 0 y F ∧ childRead k word y) →
      let prepared := idleWindowSeed origin seed
      PackedPieceHandoffWithReserve cleanupWeight reserve V (fun x y =>
        (∀ k, childRead k (x (idleTape i k)) (y (idleTape i k))) ∧
        ∀ t, (∀ k, t ≠ idleTape i k) → y t = x t)
        host worker src dst prepared
          ((∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j)))+1+(142081*(10*V+10)+1)) := by
  intro Job T P slot inner code
  obtain ⟨H,fan,host,program,source,allocate⟩ := uniformIdleWindowWithCharge i cleanupWeight T P slot inner code
  obtain ⟨worker,pack⟩ := flatWordStageWithPreservedReserve fan host program reserve
  let place := SweepFile.Exit.chart 0 H
  classical
  let origin := Function.extend place source (fun _ => none)
  refine ⟨_,fun f => embProg place id (host f),worker,fan.trans place,returnedFan fan,origin,?_,?_⟩
  · let crop := fun j : Fin 12 => (Fintype.equivFin (SweepFile.Exit.Register 0 H)) (.crop j)
    have empty (j) : origin (crop j) = none := by
      have outside : ¬ ∃ k, place k = crop j := by
        rintro ⟨k,h⟩
        have bad : SweepFile.Exit.Register.chart k = (.crop j : SweepFile.Exit.Register 0 H) :=
          (Fintype.equivFin _).injective h
        cases bad
      simp [origin,outside]
    refine ⟨crop 0,crop 1,?_,empty 0,empty 1⟩
    intro h
    have bad : (SweepFile.Exit.Register.crop 0 : SweepFile.Exit.Register 0 H) = .crop 1 :=
      (Fintype.equivFin _).injective h
    exact (by decide : (0 : Fin 12) ≠ 1) (SweepFile.Exit.Register.crop.inj bad)
  intro V childRead seed budget each
  let price := fun k => budget (idleDirectoryIndex (i,idleCopyIndex k))
  let initial := idleWindowSeed source seed
  have run := allocate seed price childRead each
  have prepared : idleWindowSeed origin seed = flatStageSeed initial := by
    have lookup (f : (Σ k, Fin (T k)) → List (Fin (prime+4))) (j) :
        (origin j).elim [] f = Function.extend place (fun k => (source k).elim [] f) (fun _ => []) j := by
      by_cases hit : ∃ k, place k = j
      · obtain ⟨k,rfl⟩ := hit
        simp [origin,place.injective.extend_apply]
      · simp [origin,Function.extend,hit]
    exact congrArg₂ (fun l r => Stacks.mk [] [] l r)
      (funext (lookup (fun p => (seed p.1).L p.2))) (funext (lookup (fun p => (seed p.1).R p.2)))
  have ledger := sumIndexed idleCopies idleCopyIndex idleCopyIndex_at (fun j => budget (idleDirectoryIndex (i,j)))
  change (idleCopies.map price).sum = _ at ledger
  rw [← ledger]
  rw [prepared]
  apply pack initial
  intro x u S words fresh
  obtain ⟨F,z,n,y,ran,paid,user,out,counters,acts,off⟩ := run x S u words.helperFan
    (fun k => ⟨words.left (idleTape i k),words.right (idleTape i k)⟩) fresh
  exact ⟨z,F,n,y,ran,fun js unique => by simpa only [Nat.add_assoc] using paid js unique,
    user,out,congrArg₂ reserve (funext (fun j => (counters j).1)) (funext (fun j => (counters j).2)),⟨acts,off⟩⟩

theorem uniformRemainderWindowWithReserve {U : Type} {Q : ℕ} (i : Fin 9)
    (reserve : (Fin 2 → List (Fin (prime+4))) → (Fin 2 → List (Fin (prime+4))) → ℕ) :
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∀ (T : Job → ℕ) (P : Job → Type) (slot : ∀ k, Fin (T k))
      (inner : ∀ k, P k → Pr (P k) (T k) Q prime U) (code : ∀ k, Pr (P k) (T k) Q prime U),
    ∃ (H : ℕ) (host : (Σ k, P k) → Pr (Σ k, P k) H Q prime U) (worker : Pr (Σ k, P k) H Q prime U)
      (src dst : Fin (142081+2) ↪ Fin H) (origin : Fin H → Option (Σ k, Fin (T k))),
    (∃ a b, a ≠ b ∧ origin a = none ∧ origin b = none) ∧
    ∀ w W, let V := (prime^w)^128*W
      ∀ (seed : ∀ k, Stacks (T k) prime) (budget : Fin nodeChildren5.length → ℕ),
      (∀ k (word : Fin V → ZMod 2) v (D : Stacks (T k) prime), D.L (slot k) = [] →
        D.R (slot k) = List.ofFn (fun j => SparseRoleCircuit.encode (word j)) →
        (∀ j, j ≠ slot k → D.L j = (seed k).L j ∧ D.R j = (seed k).R j) →
        ∃ z F n y, Exec (inner k) (code k) (mk v D) n (mk z F) ∧
          (∀ js : List _, js.Nodup → n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+
            budget (idleDirectoryIndex (i,idleCopyIndex k))) ∧ z.user = v.user ∧
          Fallback.RecordPayload (slot k) (fun _ => blank) 0 y F ∧ parentIntervalRead i k.2 w W word y) →
      let prepared := idleWindowSeed origin seed
      PackedPieceHandoffWithReserve cleanupWeight reserve V (fun x y => ∀ j : Fin W,
        let addr := fun z => flatWindowEquiv w W (windowState w z,j)
        readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
        host worker src dst prepared
          ((∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j)))+1+(142081*(10*V+10)+1)) := by
  intro Job T P slot inner code
  obtain ⟨H,host,worker,src,dst,origin,free,run⟩ :=
    uniformIdleWordHandoff i reserve T P slot inner code
  refine ⟨H,host,worker,src,dst,origin,free,?_⟩
  intro w W V seed budget each prepared x u S stored fresh
  obtain ⟨z,F,n,y,ran,paid,user,out,acts,off⟩ :=
    run V (fun k => parentIntervalRead i k.2 w W) seed budget each x u S stored fresh
  exact ⟨z,F,n,y,ran,paid,user,out,parentIdleWindow_read i w W x y acts off⟩

theorem uniformRemainderWindow {U : Type} {Q : ℕ} (i : Fin 9) :
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∀ (T : Job → ℕ) (P : Job → Type) (slot : ∀ k, Fin (T k))
      (inner : ∀ k, P k → Pr (P k) (T k) Q prime U) (code : ∀ k, Pr (P k) (T k) Q prime U),
    ∃ (H : ℕ) (host : (Σ k, P k) → Pr (Σ k, P k) H Q prime U) (worker : Pr (Σ k, P k) H Q prime U)
      (src dst : Fin (142081+2) ↪ Fin H) (origin : Fin H → Option (Σ k, Fin (T k))),
    (∃ a b, a ≠ b ∧ origin a = none ∧ origin b = none) ∧
    ∀ w W, let V := (prime^w)^128*W
      ∀ (seed : ∀ k, Stacks (T k) prime) (budget : Fin nodeChildren5.length → ℕ),
      (∀ k (word : Fin V → ZMod 2) v (D : Stacks (T k) prime), D.L (slot k) = [] →
        D.R (slot k) = List.ofFn (fun j => SparseRoleCircuit.encode (word j)) →
        (∀ j, j ≠ slot k → D.L j = (seed k).L j ∧ D.R j = (seed k).R j) →
        ∃ z F n y, Exec (inner k) (code k) (mk v D) n (mk z F) ∧
          (∀ js : List _, js.Nodup → n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+
            budget (idleDirectoryIndex (i,idleCopyIndex k))) ∧ z.user = v.user ∧
          Fallback.RecordPayload (slot k) (fun _ => blank) 0 y F ∧ parentIntervalRead i k.2 w W word y) →
      let prepared := idleWindowSeed origin seed
      PackedPieceHandoffWithCharge cleanupWeight V (fun x y => ∀ j : Fin W,
        let addr := fun z => flatWindowEquiv w W (windowState w z,j)
        readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
        host worker src dst prepared
          ((∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j)))+1+(142081*(10*V+10)+1)) := by
  simpa only [PackedPieceHandoffWithReserve,PackedPieceHandoffWithCharge,Nat.add_zero] using
    uniformRemainderWindowWithReserve (U := U) (Q := Q) i (fun _ _ => 0)

/-- A recursive handoff at each selected interval suffices for the complete
flat remainder in parent coordinates. -/
theorem inheritedRemainderHandoff (i : Fin 9) {U : Type} {Q : ℕ} :
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∀ w W, 0 < W →
    let Job := (Fin 32 × Fin 5) × Fin 222
    let T := intervalSplitTapes
    let V := (prime^w)^128*W
    let m := (prime^w)^128*(W*142080)
    let lane := fun (k : Job) => let e := idleInterval i k.2; phaseIntervalChild (e.1+1) (e.2+1) w W 64
    ∀ (budget : Fin nodeChildren5.length → ℕ),
    let price := fun j => budget (idleDirectoryIndex (i,idleCopyIndex j))
    ∀ (N : Job → ℕ) (P : Job → Type)
      (body : ∀ k, P k → Pr (P k) (N k) Q prime U) (code : ∀ k, Pr (P k) (N k) Q prime U)
      (src dst : ∀ k, Fin (142081+2) ↪ Fin (N k)) (seed : ∀ k, Stacks (N k) prime),
    (∀ k, PackedPieceHandoff (volume prime (lane k)) (fun x y =>
      ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose (one_dvd (lane k).rows) (x r.castSucc))
      (body k) (code k) (src k) (dst k) (seed k) (price k)) →
    PackedWindowHandoff U Q m (fun x y => ∀ j : Fin (W*142080),
      let addr := fun z => flatWindowEquiv w (W*142080) (windowState w z,j)
      readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
      ((∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j))) + 35520 *
        (((298*(T+5)+5)*142080+142081*8)*V + (142081*10+31)) + 1 + 142081*(8*m+10)+1) := by
  intro capacity w W hW Job T V m lane budget price N P body code src dst seed child
  obtain ⟨H,input,output,host,program,initial,window⟩ :=
    inheritedWindow_exec i w W hW capacity N P price body code src dst seed child
  have listed := sumIndexed idleCopies idleCopyIndex idleCopyIndex_at (fun j => budget (idleDirectoryIndex (i,j)))
  change (idleCopies.map price).sum = _ at listed
  rw [← listed]
  refine ⟨_,H,host,program,input,output,initial,?_⟩
  intro x u S words fresh
  obtain ⟨z,F,n,y,ran,paid,user,out,acts,off⟩ := window x u S words fresh
  exact ⟨z,F,n,y,ran,paid,user,out,parentIdleWindow_read i w (W*142080) x y acts off⟩

theorem inheritedRemainderWithCharge (i : Fin 9) {U : Type} {Q : ℕ} :
    ∀ (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q),
    let split : Pr Empty intervalSplitTapes Q prime U := intervalPrepare.seq (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
    ∀ w W, 0 < W →
    let Job := (Fin 32 × Fin 5) × Fin 222
    let T := intervalSplitTapes
    let V := (prime^w)^128*W
    let m := (prime^w)^128*(W*142080)
    let lane := fun (k : Job) => let e := idleInterval i k.2; phaseIntervalChild (e.1+1) (e.2+1) w W 64
    ∀ (budget : Fin nodeChildren5.length → ℕ),
    let price := fun j => budget (idleDirectoryIndex (i,idleCopyIndex j))
    ∀ (N : Job → ℕ) (P : Job → Type)
      (body : ∀ k, P k → Pr (P k) (N k) Q prime U) (code : ∀ k, Pr (P k) (N k) Q prime U)
      (src dst : ∀ k, Fin (142081+2) ↪ Fin (N k)) (seed : ∀ k, Stacks (N k) prime),
    (∀ k, PackedPieceHandoffWithCharge cleanupWeight (volume prime (lane k)) (fun x y =>
      ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose (one_dvd (lane k).rows) (x r.castSucc))
      (body k) (code k) (src k) (dst k) (seed k) (price k)) →
    ∃ (R : Type) (H : ℕ) (host : R → Pr R H Q prime U), ∃ program input output initial,
    PackedPieceHandoffWithCharge cleanupWeight m (fun x y => ∀ j : Fin (W*142080),
      let addr := fun z => flatWindowEquiv w (W*142080) (windowState w z,j)
      readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
      host program input output initial
      ((∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j))) + 35520 *
        ((1+6*Fast.Main.mnProgPush split)*((149*(T+5)+5)*(V*142080)+24)+
          (142081*(8*V+10+2*V)+1)+13*(149*(V*142080)*(T+5)+6)) + 1 + (142081*(10*m+10)+1)) := by
  intro capacity split w W hW Job T V m lane budget price N P body code src dst seed child
  obtain ⟨H,input,output,host,program,initial,window⟩ :=
    inheritedWindowWithCharge i w W hW capacity N P price body code src dst seed child
  have listed := sumIndexed idleCopies idleCopyIndex idleCopyIndex_at (fun j => budget (idleDirectoryIndex (i,j)))
  change (idleCopies.map price).sum = _ at listed
  rw [← listed]
  refine ⟨_,H,host,program,input,output,initial,?_⟩
  intro x u S words fresh
  obtain ⟨z,F,n,y,ran,paid,user,out,acts,off⟩ := window x u S words fresh
  exact ⟨z,F,n,y,ran,paid,user,out,parentIdleWindow_read i w (W*142080) x y acts off⟩

/-- Adding the nine physical remainders leaves exactly the complementary
child budgets available for the sweeps. -/
theorem inheritedRemainderTotal (localWork : Fin 9 → ℕ) (budget : Fin nodeChildren5.length → ℕ) :
    (∑ i : Fin 9, ((∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j))) + localWork i)) +
      (∑ j ∈ (Finset.univ.map idleDirectoryIndex)ᶜ, budget j) =
      (∑ i, localWork i) + ∑ j, budget j := by
  classical
  have partition := Finset.sum_add_sum_compl (Finset.univ.map idleDirectoryIndex) budget
  rw [Finset.sum_map] at partition
  rw [Finset.sum_add_distrib,← Fintype.sum_prod_type']
  simpa only [Function.comp_apply,add_assoc,add_left_comm,add_comm] using
    congrArg ((∑ i, localWork i) + ·) partition

/-- Assemble the flat node from the nine sweeps and the actual interval
children, with one control capacity for all sizes. -/
theorem flatNodeFromIntervals {U : Type} :
    ∃ states : ℕ, ∀ {Q w W : ℕ}, states ≤ Q → 0 < W →
    let V := (prime^w)^128*W
    let m := (prime^w)^128*(W*142080)
    let lane := fun i j => let e := idleInterval i j; phaseIntervalChild (e.1+1) (e.2+1) w W 64
    ∀ (budget : Fin nodeChildren5.length → ℕ) (sweep : Fin 9 → ℕ),
    (∀ i, PackedWindowHandoff U Q m (fun x y => ∀ j : Fin (W*142080),
      let addr := fun z => flatWindowEquiv w (W*142080) (windowState w z,j)
      readRoles addr y = (Piece.stage i).run (readRoles addr x)) (sweep i)) →
    (∀ i (j : (Fin 32 × Fin 5) × Fin 222), PackedWindowHandoff U Q (volume prime (lane i j.2)) (fun x y =>
      ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose (one_dvd (lane i j.2).rows) (x r.castSucc))
      (budget (idleDirectoryIndex (i,idleCopyIndex j)))) →
    let idle := fun i => (∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j))) +
      35520 * (((298*(intervalSplitTapes+5)+5)*142080+142081*8)*V + (142081*10+31)) +
      1 + 142081*(8*m+10)+1
    PackedWindowHandoff U Q m (packedChildOutput w m)
      ((∑ i, sweep i)+(∑ i, idle i)+9*(2*(76*17760*m*(142081+7)+6)+1+(142081*(8*m+10)+1))+2) := by
  obtain ⟨bridge,assemble⟩ := assembledFlatNode (U := U)
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  refine ⟨max bridge (q+q),?_⟩
  intro Q w W fits hW V m lane budget sweep sweeps children idle
  have capacity := (le_max_right _ _).trans fits
  have pos : 0 < m := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos hW (by decide))
  apply assemble (w := w) (W := W*142080) ((le_max_left _ _).trans fits) rfl pos (Equiv.refl _) sweep idle sweeps
  intro i
  choose P N body code src dst seed child using children i
  exact inheritedRemainderHandoff i capacity w W hW budget N P body code src dst seed child

private theorem intervalRowRate (factor T V m : ℕ) (small : V ≤ m) (pos : 0 < m) :
    factor*((149*(T+5)+5)*m+24)+(142081*(8*V+10+2*V)+1)+13*(149*m*(T+5)+6) ≤
      (factor*((149*(T+5)+5)+24)+142081*20+1+13*(149*(T+5)+6))*m := by
  have setup := Nat.mul_le_mul_left factor
    (show (149*(T+5)+5)*m+24 ≤ (149*(T+5)+5+24)*m by
      rw [Nat.add_mul (149*(T+5)+5) 24]; omega)
  nlinarith only [setup,small,pos]

/-- Charge each child-directory entry once across sweeps and remainders. The
remaining cost is the local sweep work plus a fixed rate per parent cell. -/
theorem flatNodeFromIntervalsWithCharge {U : Type} :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ rate : ℕ, ∀ w W : ℕ, 0 < W →
    let m := (prime^w)^128*(W*142080)
    let lane := fun i j => let e := idleInterval i j; phaseIntervalChild (e.1+1) (e.2+1) w W 64
    ∀ (price : ℕ → ℕ) (sweepWork : Fin 9 → ℕ),
    let stageBill := fun i => ((List.range' (stageChildStart i)
      (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map price).sum
    let sweep := fun i => sweepWork i+stageBill i
    (∀ i, PackedWindowHandoffWithCharge U Q m (fun x y => ∀ j : Fin (W*142080),
      let addr := fun z => flatWindowEquiv w (W*142080) (windowState w z,j)
      readRoles addr y = (Piece.stage i).run (readRoles addr x)) (sweep i)) →
    (∀ i (j : (Fin 32 × Fin 5) × Fin 222), PackedWindowHandoffWithCharge U Q (volume prime (lane i j.2)) (fun x y =>
      ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose (one_dvd (lane i j.2).rows) (x r.castSucc))
      (price (idleDirectoryIndex (i,idleCopyIndex j)).val)) →
    PackedWindowHandoffWithCharge U Q m (packedChildOutput w m)
      ((∑ i, sweepWork i)+(∑ j : Fin nodeChildren5.length, price j.val)+rate*m) := by
  obtain ⟨bridge,assemble⟩ := assembledFlatNodeWithCharge (U := U)
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  refine ⟨max bridge (q+q),?_⟩
  intro Q fits
  have capacity : q+q ≤ Q := (le_max_right _ _).trans fits
  obtain ⟨bridgeRate,node⟩ := assemble ((le_max_left _ _).trans fits)
  let T := intervalSplitTapes
  let split : Pr Empty T Q prime U := intervalPrepare.seq (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
  let factor := 1+6*Fast.Main.mnProgPush split
  let rowRate := factor*((149*(T+5)+5)+24)+142081*20+1+13*(149*(T+5)+6)
  let windowRate := 35520*rowRate+1+142081*20+1
  refine ⟨9*windowRate+bridgeRate,?_⟩
  intro w W hW m lane price sweepWork stageBill sweep sweeps children
  let V := (prime^w)^128*W
  let budget := fun j : Fin nodeChildren5.length => price j.val
  have pos : 0 < m := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos hW (by decide))
  have span : V*142080 = m := Nat.mul_assoc _ _ _
  have small : V ≤ m := by omega
  let overhead := factor*((149*(T+5)+5)*m+24)+(142081*(8*V+10+2*V)+1)+13*(149*m*(T+5)+6)
  have rowBound := intervalRowRate factor T V m small pos
  change overhead ≤ rowRate*m at rowBound
  let directory := fun i => ∑ j : Fin idleCopies.length, budget (idleDirectoryIndex (i,j))
  let localWork := 35520*overhead+1+(142081*(10*m+10)+1)
  let idle := fun i => directory i+localWork
  have windowBound : localWork ≤ windowRate*m := by
    dsimp only [localWork,windowRate]
    nlinarith only [rowBound,pos]
  obtain ⟨P,N,body,code,src,dst,seed,run⟩ :=
    node (w := w) (W := W*142080) rfl pos (Equiv.refl _) sweep idle sweeps (by
      intro i
      choose P N body code src dst seed child using children i
      have worker := inheritedRemainderWithCharge i capacity w W hW budget N P body code src dst seed child
      change PackedWindowHandoffWithCharge U Q m _ (idle i)
      have cost : idle i = directory i+35520*(factor*((149*(T+5)+5)*(V*142080)+24)+
          (142081*(8*V+10+2*V)+1)+13*(149*(V*142080)*(T+5)+6))+1+(142081*(10*m+10)+1) := by
        rw [span]
        simp only [idle,localWork,overhead,Nat.add_assoc]
      rw [cost]
      exact worker)
  refine ⟨P,N,body,code,src,dst,seed,?_⟩
  intro x u S words fresh
  obtain ⟨z,F,n,y,ran,paid,rest⟩ := run x u S words fresh
  refine ⟨z,F,n,y,ran,?_,rest⟩
  intro js distinct
  have h := paid js distinct
  simp only [idle,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Nat.add_mul,Nat.mul_assoc]
  change n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+((∑ i, sweep i)+((∑ i, directory i)+9*localWork)+bridgeRate*m) at h
  have partition := nodeChildDirectoryBill price
  change (∑ i, stageBill i)+(∑ i, directory i) = _ at partition
  simp only [sweep,Finset.sum_add_distrib] at h
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
