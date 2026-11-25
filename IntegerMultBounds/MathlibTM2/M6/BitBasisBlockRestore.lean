module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseRankRoute
public import IntegerMultBounds.MathlibTM2.M6.BitSweepBlockScan
import IntegerMultBounds.MathlibTM2.M6.BitInheritedWorkerSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

private noncomputable abbrev blockBank {w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (x : Fin ((prime^w)^16*W) → ZMod 2) :=
  SharedBankStageInput.raw (FlatCoordinateShiftSharedBank.common (d := 16) (b := w) (W := W)
    (fun i => SparseRoleCircuit.encode (x i))) (FlatCoordinateCleanSchedule.tapeCount stages)

private theorem blockSource {w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (x : Fin ((prime^w)^16*W) → ZMod 2) (z : ℤ) :
    (blockBank stages x).tape (segmentSource stages) z =
      RadixToBinary.binaryEncoding.encode (putWord (fun _ => blank) 0 ((List.ofFn x).map SparseRoleCircuit.encode) z) := by
  rw [List.map_ofFn]
  rfl

private theorem basisSweep {w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (word : Fin ((prime^w)^16*W) → ZMod 2) (S : Stacks (FlatCoordinateCleanSchedule.tapeCount stages) prime)
    (rep : RepT (blockBank stages word) S.L S.R)
    (payload : RecordPayload (segmentSource stages) (fun _ => blank) 0 word S)
    (i : Fin (FlatCoordinateCleanSchedule.tapeCount stages)) :
    let seed := basisHeaderStacks stages w W
    sweep (S.L i) (S.R i) =
      if i = segmentSource stages then List.ofFn (fun k => SparseRoleCircuit.encode (word k))
      else (seed.L i).reverse ++ seed.R i := by
  intro seed
  by_cases src : i = segmentSource stages
  · subst i
    simp only [ite_true,eq_self]
    apply filter_window _ _ 0
    · simp only [List.mem_ofFn,not_exists]
      intro k
      by_cases h : word k = 1 <;> simp [SparseRoleCircuit.encode,bitSymbol,blank,Fin.ext_iff,h]
    · intro z
      have h := (payload z).symm
      rwa [encodedOwnerCell,putWord_blank_zero] at h
  simp only [src,ite_false]
  have cells (z : ℤ) := rep i z
  have stored (z : ℤ) := basisHeaderStacks_rep stages word i z
  simp only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne src] at stored
  have reads (z : ℤ) : readAt blank (seed.L i) (seed.R i) z = readAt blank (S.L i) (S.R i) z := by
    let bank := blockBank stages word
    have a := stored (z+bank.head i)
    have b := cells (z+bank.head i)
    simpa only [bank,blockBank,add_sub_cancel_right] using a.symm.trans b
  by_cases header : i.val = 2 ∨ i.val = 3
  · have left : seed.L i = [separator] := by simp [seed,basisHeaderStacks,header]
    rw [left]
    apply filter_window _ _ 1
    · rcases header with h | h <;> simp [seed,basisHeaderStacks,h,separator,blank,bitSymbol,Fin.ext_iff]
    · intro z
      have h := reads (z-1)
      rwa [left,readAt_single] at h
  · have left : seed.L i = [] := by simp [seed,basisHeaderStacks,header]
    have right : seed.R i = [] := by simp [seed,basisHeaderStacks,not_or.mp header]
    rw [left,right]
    apply filter_window _ _ 0 ([] : List (Fin (prime+4))) (by simp)
    intro z
    simpa [left,right,readAt_nil_left] using reads (z-0)

/-- Normalize the represented basis output and put the two binary header
heads back after their separators. All other left stacks are empty. -/
private theorem restoreBasisBlock {P U : Type} {Q w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (body : P → Pr P (FlatCoordinateCleanSchedule.tapeCount stages) Q prime U)
    (word : Fin ((prime^w)^16*W) → ZMod 2) :
    let T := FlatCoordinateCleanSchedule.tapeCount stages
    let all := List.finRange T
    let headers := all.filter (fun i => decide (i.val = 2 ∨ i.val = 3))
    let slot := segmentSource stages
    let seed := basisHeaderStacks stages w W
    ∀ u S, RepT (blockBank stages word) S.L S.R →
      RecordPayload slot (fun _ => blank) 0 word S →
      ∃ z n, z.user = u.user ∧ n ≤ (all.map (fun i => 6*((S.L i).length+(S.R i).length)+6)).sum+headers.length+2 ∧
        Exec body ((normList all).seq (Host.shiftList headers)) (mk u S) n
          (mk z {S with L := seed.L, R := Function.update seed.R slot (List.ofFn (fun k => SparseRoleCircuit.encode (word k)))}) := by
  intro T all headers slot seed u S rep payload
  let bits := List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (word k))
  let words := fun i => if i = slot then bits else (seed.L i).reverse ++ seed.R i
  have swept i : sweep (S.L i) (S.R i) = words i :=
    basisSweep stages word S rep payload i
  obtain ⟨a,k,ua,paid,norm⟩ := normList_exec body all (List.nodup_finRange _) u S
  let D := {S with L := fun _ => [], R := words}
  have clean : Exec body (normList all) (mk u S) k (mk a D) := by
    simpa only [all,List.mem_finRange,ite_true,swept,D] using norm
  have nd := (List.nodup_finRange T).filter (fun i => decide (i.val = 2 ∨ i.val = 3))
  obtain ⟨z,uz,shift⟩ := Host.shiftList_exec body headers nd a D
  refine ⟨z,k+(headers.length+1),uz.trans ua,by omega,?_⟩
  apply (clean.seq shift).cast rfl
  congr 1
  apply Stacks.ext
  · rfl
  · rfl
  all_goals
    funext i
    have mem : i ∈ headers ↔ i.val = 2 ∨ i.val = 3 := by simp [headers,all]
    by_cases src : i = slot
    · subst i
      simp [D,words,headers,all,seed,slot,segmentSource,basisHeaderStacks,bits]
    · by_cases h : i.val = 2 ∨ i.val = 3
      · simp [D,words,mem,h,src,Function.update_of_ne,seed,basisHeaderStacks]
      · simp [D,words,mem,h,src,Function.update_of_ne,seed,basisHeaderStacks]

/-- A basis block returns its exact encoded output and its reusable header
stacks. The bound includes removal of explicit blanks left by simulation. -/
private theorem exactBasisBlock_exec {P U : Type} {Q w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (body : P → Pr P (FlatCoordinateCleanSchedule.tapeCount stages) Q prime U)
    (capacity : _ ≤ Q) (x y : Fin ((prime^w)^16*W) → ZMod 2)
    (pass : HoareTime (FlatCoordinateCleanSchedule.program stages) (fun z => z = blockBank stages x)
      (fun z => z = blockBank stages y) (FlatCoordinateCleanSchedule.constant stages*((prime^w)^16*W))) :
    let T := FlatCoordinateCleanSchedule.tapeCount stages
    let all := List.finRange T
    let headers := all.filter (fun i => decide (i.val = 2 ∨ i.val = 3))
    let code := (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program stages) capacity)).seq
      ((normList all).seq (Host.shiftList headers))
    let cost := FlatCoordinateCleanSchedule.constant stages*((prime^w)^16*W)
    let seed := basisHeaderStacks stages w W
    ∀ u S B, RepT (blockBank stages x) S.L S.R → (∀ i, (S.L i).length+(S.R i).length ≤ B) →
      ∃ z n, z.user = u.user ∧ n ≤ cost*(T+5)+6 + T*(6*(B+2*cost)+6)+headers.length+2 ∧
        Exec body code (mk u S) n (mk z {S with L := seed.L, R := Function.update seed.R (segmentSource stages) (List.ofFn (fun k => SparseRoleCircuit.encode (y k)))}) := by
  intro T all headers code cost seed u S B ready stock
  obtain ⟨a,D,b,eqn,rep,ua,ip,op,bound,n,paid,run⟩ := foreign_exec (body := body) _ (HoareTime.liftQ capacity pass)
    u S _ rfl ready
  subst b
  have payload : RecordPayload (segmentSource stages) (fun _ => blank) 0 y D := by
    intro h
    rw [← blockSource]
    exact (rep (segmentSource stages) h).symm
  obtain ⟨z,k,uz,bill,restore⟩ := restoreBasisBlock stages body y a D rep payload
  have sum : (all.map (fun i => 6*((D.L i).length+(D.R i).length)+6)).sum ≤ T*(6*(B+2*cost)+6) := by
    calc
      _ ≤ (all.map (fun _ => 6*(B+2*cost)+6)).sum := by
        apply List.sum_le_sum
        intro i _
        have growth : (D.L i).length+(D.R i).length ≤ (S.L i).length+(S.R i).length+2*cost := bound i
        have := stock i
        omega
      _ = _ := by simp [all]
  change n ≤ cost*(T+5)+6 at paid
  change k ≤ (all.map (fun i => 6*((D.L i).length+(D.R i).length)+6)).sum+headers.length+2 at bill
  refine ⟨z,n+k,uz.trans ua,by omega,?_⟩
  apply (run.seq restore).cast rfl
  rw [ip,op]

/-- Fixed basis scan; both block dimensions are read from the seed tapes. -/
noncomputable def basisScan {P U : Type} {T Q : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (capacity : stateCount (FlatCoordinateCleanSchedule.program stages) ≤ Q) (r : Fin 6 ↪ Fin T) (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin T) :
    Pr P T Q prime U :=
  let all := List.finRange (FlatCoordinateCleanSchedule.tapeCount stages)
  let headers := all.filter (fun i => decide (i.val = 2 ∨ i.val = 3))
  let worker := (foreign (P := Empty) (U := U) (liftQ (FlatCoordinateCleanSchedule.program stages) capacity)).seq
    ((normList all).seq (Host.shiftList headers))
  sweepBlockScan ((Fin.castAddEmb 1).trans r) ((Mult.ShortConv.copyPrefix (r 5) (r 0) (r 1) (r 3) (r 4)).seq
    (embProg ports (Empty.elim : Empty → P) worker))

open M8.Machine.Segments in
/-- Compile one fixed basis program for a list of equal-sized blocks on
the owner tape. The copied block is the only shared basis register. -/
theorem basisBlockScan_exec {P U : Type} {T Q w W : ℕ} (C : Matrix (Fin 8) (Fin 8) ℚ)
    (pass : CopyBasisPass C) (positive : 0 < W) (body : P → Pr P T Q prime U) (r : Fin 6 ↪ Fin T) :
    let stages := description _ pass.good
    ∀ (capacity : _ ≤ Q) (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin T),
    ports (segmentSource stages) = r 1 →
    (∀ i, ports i ≠ r 0 ∧ ports i ≠ r 2) → ∀ (blocks N : ℕ)
      (size : blocks*((prime^w)^16*W) = N) (input : Fin N → ZMod 2),
    let cell := fun (b : Fin blocks) (j : Fin ((prime^w)^16*W)) => (finProdFinEquiv (b,j)).cast size
    ∃ output : Fin N → ZMod 2,
    (∀ i s j, let ops := (M8.Exchange.transformOps C C).map (AffineFieldProgram.mapOp (IntegerMultBounds.Swap.Modular.ratMod (prime^w)))
      output (cell i (FlatCoordinateLayout.index (AffineFieldCoordinates.embed (AffineFieldProgram.run ops s)) j)) =
        input (cell i (FlatCoordinateLayout.index (AffineFieldCoordinates.embed s) j))) ∧
    let K := FlatCoordinateCleanSchedule.tapeCount stages
    let all := List.finRange K
    let headers := all.filter (fun i => decide (i.val = 2 ∨ i.val = 3))
    let localCode := (foreign (P := Empty) (U := U) (liftQ (FlatCoordinateCleanSchedule.program stages) capacity)).seq
      ((normList all).seq (Host.shiftList headers))
    let worker := embProg ports (Empty.elim : Empty → P) localCode
    let writer := (Mult.ShortConv.copyPrefix (r 5) (r 0) (r 1) (r 3) (r 4)).seq worker
    let L := (prime^w)^16*W
    let cost := FlatCoordinateCleanSchedule.constant stages*L
    let seed := basisHeaderStacks stages w W
    let encode := fun x : Fin N → ZMod 2 => List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (x k))
    let B := 2*L+1
    ∀ u S,
    S.R (r 0) = encode input → (S.R (r 5)).length = L →
    (∀ i : Fin 5, i ≠ 0 → S.R (r (i.castAdd 1)) = []) →
    (∀ i, S.L (ports i) = seed.L i) →
    (∀ i, i ≠ segmentSource stages → S.R (ports i) = seed.R i) →
    ∃ z n, z.user = u.user ∧ n ≤ blocks*(cost*(K+5)+6+K*(6*(B+2*cost)+6)+headers.length+2+20*L+22)+4 ∧
      Exec body (sweepBlockScan ((Fin.castAddEmb 1).trans r) writer) (mk u S) n
        (mk z {S with R := Function.update S.R (r 0) (encode output)}) := by
  intro stages capacity ports shared apart blocks N size input cell
  subst N
  let piece := fun i j => input (cell i j)
  choose result passes reads using fun i => copySegment_runs _ pass.good positive (piece i) (pass.legal w)
  let output := fun k => Function.uncurry result (finProdFinEquiv.symm k)
  have atCell i j : output (cell i j) = result i j := by
    change Function.uncurry result (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = _
    rw [Equiv.symm_apply_apply]; rfl
  refine ⟨output,fun i s j => (atCell i _).trans (reads i s j),?_⟩
  intro K all headers localCode worker writer L cost seed encode B u S source count blank left right
  let bits := fun x : Fin L → ZMod 2 => List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (x k))
  have pack (word : Fin (blocks*L) → ZMod 2) :
      encode word = (List.finRange blocks).flatMap (fun i => bits (fun j => word (cell i j))) := by
    change List.ofFn (fun k : Fin (blocks*L) => SparseRoleCircuit.encode (a := prime) (word k)) =
      (List.finRange blocks).flatMap (fun i => List.ofFn fun j : Fin L => SparseRoleCircuit.encode (word (finProdFinEquiv (i,j))))
    simp only [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]
    simpa only [finProdFinEquiv,Equiv.coe_fn_mk,Nat.add_comm,Nat.mul_comm] using
      List.ofFn_mul (fun k => SparseRoleCircuit.encode (a := prime) (word k))
  rw [pack input] at source
  rw [pack output]
  simp only [atCell]
  have pos : 0 < L := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) positive
  have fits : L ≤ B := by dsimp [B]; omega
  have basePos := pow_pos Shared50ModularControl.prime_prime.pos w
  have radix : prime^w ≤ (prime^w)^16 :=
    le_self_pow₀ (by omega) (by decide)
  have wSmall : w ≤ L := ((Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left Shared50ModularControl.prime_prime.two_le w)).trans radix).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left pos))
  have WSmall : W ≤ L := Nat.le_mul_of_pos_left _ (pow_pos basePos _)
  have stock (j) : (seed.L j).length+(seed.R j).length ≤ B := by
    have hw := FlatCoordinateDimensions.bits_length_le_twice wSmall pos
    have hW := FlatCoordinateDimensions.bits_length_le_twice WSmall pos
    simp only [seed,basisHeaderStacks,B]
    split_ifs <;> simp_all only [List.length_cons,List.length_nil,List.length_map] <;> omega
  have scan := countedBlockScan_exec body r worker (List.finRange blocks) (bits ∘ piece) (bits ∘ result) L
    (cost*(K+5)+6+K*(6*(B+2*cost)+6)+headers.length+2) pos
    (fun i => by simp [bits]) u S source count blank
  simp only [List.length_finRange] at scan
  apply scan
  intro i a D payload unchanged frame
  let slot := segmentSource stages
  have leftAt j : D.L (ports j) = seed.L j := unchanged ▸ left j
  have rightAt j (ne : j ≠ slot) : D.R (ports j) = seed.R j :=
    (frame _ (apart j).1 (shared ▸ ports.injective.ne ne) (apart j).2).trans (right j ne)
  have srcLeft : D.L (ports slot) = [] := (leftAt slot).trans (by simp [seed,basisHeaderStacks,slot,segmentSource])
  have srcRight : D.R (ports slot) = bits (piece i) := shared ▸ payload
  have ready : RepT (blockBank stages (piece i)) (embStk ports D).L (embStk ports D).R := by
    intro j z
    by_cases eqn : j = slot
    · subst j
      have rep := recordPayload_of_encodedWord (ports slot) (piece i) D srcLeft srcRight z
      rw [show slot = segmentSource stages from rfl,blockSource]
      exact rep.symm
    · change j ≠ segmentSource stages at eqn
      have rep := basisHeaderStacks_rep stages (piece i) j z
      simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne eqn,
        embStk,Function.comp_apply,leftAt,rightAt j eqn,blockBank] using rep
  obtain ⟨b,n,ub,price,run⟩ := exactBasisBlock_exec stages (P := Empty) Empty.elim capacity _ _ (passes i)
    (embDn ports a) (embStk ports D) B ready (by
      intro j
      change (D.L (ports j)).length+(D.R (ports j)).length ≤ B
      by_cases eqn : j = slot
      · subst j; simpa only [srcLeft,srcRight,bits,List.length_nil,List.length_ofFn,Nat.zero_add] using fits
      · rw [leftAt,rightAt j eqn]; exact stock j)
  have finalStacks : ({embStk ports D with L := seed.L, R := Function.update seed.R slot (bits (result i))} : Stacks K prime) =
      {embStk ports D with R := Function.update (embStk ports D).R slot (bits (result i))} := by
    apply Stacks.ext
    · rfl
    · rfl
    · exact funext (fun j => (leftAt j).symm)
    · funext j; by_cases eqn : j = slot
      · subst j; simp
      · simpa only [Function.update_of_ne eqn,embStk,Function.comp_apply] using (rightAt j eqn).symm
  rw [finalStacks] at run
  obtain ⟨z,_,uz,placed⟩ := exec_emb_ovr (ι := (Empty.elim : Empty → P)) ports.injective (body' := body) (fun f : Empty => f.elim)
    run a rfl D rfl
  refine ⟨z,n,uz.trans ub,price,?_⟩
  simpa only [worker,localCode,headers,all,K,embOvr_updR ports.injective,embOvr_stk,slot,shared,Function.comp_apply] using placed

open M8.Machine.Segments RecursiveInterchangeLayout in
/-- Run the basis change on the full serialized parent. Its charge is
linear in the parent volume for any inherited spectator dimensions. -/
theorem parentBasisScan {P U : Type} {T Q : ℕ} (C : Matrix (Fin 8) (Fin 8) ℚ) (pass : CopyBasisPass C)
    (body : P → Pr P T Q prime U) (r : Fin 6 ↪ Fin T) :
    let stages := description _ pass.good
    ∀ (capacity : _ ≤ Q) (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin T),
    ports (segmentSource stages) = r 1 → (∀ i, ports i ≠ r 0 ∧ ports i ≠ r 2) →
    ∃ rate, ∀ (v : Descriptor) (width : v.width = 64) (w : ℕ),
    let M := prime^w
    let W := M^48*v.between*M^64*v.afterD
    let N := volume M v
    let seed := basisHeaderStacks stages w W
    0 < W → ∀ x : Fin N → ZMod 2, ∃ y : Fin N → ZMod 2,
    (∀ (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH) (mid : Fin v.between) (post : Fin v.afterD)
       (idle : Fin 112 → ZMod M) s,
      let addr := fun state =>
        let z := Fin.append (AffineFieldCoordinates.embed state) idle
        index M v a row before (FlatCoordinateLayout.rank (fun k : Fin 64 => z (k.castAdd 64))).val mid
          (FlatCoordinateLayout.rank (fun k : Fin 64 => z (k.natAdd 64))).val post
      let ops := (M8.Exchange.transformOps C C).map (AffineFieldProgram.mapOp (IntegerMultBounds.Swap.Modular.ratMod M))
      ext y (addr (AffineFieldProgram.run ops s)) = ext x (addr s)) ∧
    ∀ u S, let bits := fun f : Fin N → ZMod 2 => List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (f k))
    S.R (r 0) = bits x → (S.R (r 5)).length = M^16*W →
    (∀ i : Fin 5, i ≠ 0 → S.R (r (i.castAdd 1)) = []) →
    (∀ i, S.L (ports i) = seed.L i) → (∀ i, i ≠ segmentSource stages → S.R (ports i) = seed.R i) →
    ∃ z n, z.user = u.user ∧ n ≤ rate*N+4 ∧ Exec body (basisScan stages capacity r ports) (mk u S) n
      (mk z {S with R := Function.update S.R (r 0) (bits y)}) := by
  intro stages capacity ports shared apart
  let K := FlatCoordinateCleanSchedule.tapeCount stages
  let c := FlatCoordinateCleanSchedule.constant stages
  let headers := (List.finRange K).filter (fun i => decide (i.val = 2 ∨ i.val = 3))
  refine ⟨c*(K+5)+6+K*(6*(3+2*c)+6)+headers.length+2+20+22,?_⟩
  intro v width w M W N seed pos x
  let blocks := v.beforeRows*v.rows*v.beforeH
  let L := M^16*W
  have size : blocks*L = N := by simpa only [Nat.one_mul] using phaseBasisBlocks_cost M v width 1
  have live : 0 < L := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) pos
  obtain ⟨y,read,run⟩ := basisBlockScan_exec C pass pos body r capacity ports shared apart blocks N size x
  refine ⟨y,?_,?_⟩
  · intro a row before mid post idle s addr ops
    let b : Fin blocks := finProdFinEquiv (finProdFinEquiv (a,row),before)
    let h := fun j : Fin 48 => idle (j.castAdd 64)
    let t := fun j : Fin 64 => idle (j.natAdd 48)
    let payload : Fin W := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (FlatCoordinateLayout.rank h,mid),
      FlatCoordinateLayout.rank t),post)
    let cell := fun (state : IntegerMultBounds.Swap.Shear.State (Fin 8) (ZMod M)) => (finProdFinEquiv (b,FlatCoordinateLayout.index (AffineFieldCoordinates.embed state) payload)).cast size
    have locate state : (cell state).val = addr state := by
      have join : Fin.append h t = idle := by funext j; induction j using Fin.addCases <;> simp [h,t]
      have eqn := phaseBasisBlock_index (M := M) v width a row before mid post (AffineFieldCoordinates.embed state) h t
      rw [join] at eqn
      dsimp only [addr]
      rw [eqn]
      simp only [cell,b,payload,Fin.val_cast,finProdFinEquiv,Equiv.coe_fn_mk,FlatCoordinateLayout.index_val,W]
      ring
    rw [← locate,← locate,ext_apply,ext_apply]
    exact read b s payload
  · intro u S bits source count blank left right
    obtain ⟨z,n,user,paid,exec⟩ := run u S source count blank left right
    refine ⟨z,n,user,?_,exec⟩
    change n ≤ blocks*(c*L*(K+5)+6+K*(6*(2*L+1+2*(c*L))+6)+headers.length+2+20*L+22)+4 at paid
    rw [← size,Nat.mul_left_comm _ blocks]
    apply paid.trans
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    have h : 1 ≤ L := live
    have mul (d : ℕ) : d ≤ d*L := Nat.le_mul_of_pos_right _ live
    nlinarith only [mul (6+K*12+headers.length+2+22)]

end IntegerMultBounds.MathlibTM2.M6.BitNode
