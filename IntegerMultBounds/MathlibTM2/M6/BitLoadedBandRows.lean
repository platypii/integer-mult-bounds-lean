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
      (∀ j, (∀ i, src i ≠ j) → place j = bank j) ∧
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
  refine ⟨place,shared,privateAt,?_⟩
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

private theorem mergedBandBudget (c : CutoffNodeInput) (active : c.cutoff < c.node.width)
    (rate N : ℕ) (D R : ℝ) :
    let entry := rate+19*149*142080*(intervalSplitTapes+5)+3*4*301*142080+4*N+1
    let budget := fun A => cutoffTreeBudget A R c.cutoff (c.depth-c.path.length) c.node
    rate*c.cells+(budget D+10*c.cells.size+22)+(19*(149*(c.cells*142080)*(intervalSplitTapes+5)+7)+13)+3*(4*(301*(c.cells*142080)+2)+4)+4*N+1 ≤
      budget (max 0 D+((entry+21 : ℕ) : ℝ)) := by
  intro entry budget
  have positive : 0 < c.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos c.idlePositive (by decide))
  have size : c.cells.size ≤ c.cells := Nat.size_le.mpr Nat.lt_two_pow_self
  have fixed := Nat.le_mul_of_pos_right (4*N+1) positive
  let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
  have room := cutoffRecordEntry_le c entry (budget D) D (max 0 D+((entry+21 : ℕ) : ℝ)) R
    active le_rfl le_rfl
  apply le_trans _ room
  dsimp only [entry]
  simp only [Nat.add_mul,Nat.mul_add] at *
  ring_nf at *
  omega

/-- The concrete band branch initializes its own private suffix on the caller's
tapes, then executes the packed transpose on the live row bank. -/
theorem initializedRecursiveBand {Config A U : Type} {T : ℕ} (input : Config → CutoffNodeInput)
    (blocks : Config → ℕ) (positive : ∀ x, (input x).root.Positive)
    (rows : ∀ x, 142080^((input x).depth+1) ∣ (input x).root.rows)
    (label : ∀ x, (input x).root.beforeH = blocks x*prime^(64*(input x).root.width))
    (active : ∀ x, (input x).cutoff < (input x).node.width)
    (band : ∀ x, 49*((input x).w+1) ≤ 64*(input x).cutoff) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (body : P → Pr P N Q prime U) (src dst : Fin (142081+2) ↪ Fin N) (D R : ℝ),
    (∀ x, let c := input x
      ∀ lam : ℝ, M8.Machine.BudgetBound.tau ≤ lam → 1-Layer.SelectedMoments.bitSaving < lam →
      (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node : ℝ) ≤
        (2*D/(1-((42 : ℝ)/64)^(lam-(1-Layer.SelectedMoments.bitSaving)))*(c.node.width : ℝ)^lam+
          R*(c.node.width : ℝ)^(1-Layer.SelectedMoments.bitSaving)*
            (c.cutoff : ℝ)^(1-(1-Layer.SelectedMoments.bitSaving)))*RecursiveInterchangeLayout.volume prime c.node) ∧
    ∀ (fan : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T),
    let bank := Fin.natAddEmb T (m := N)
    let headers := fun i => (fields i).castAdd N
    ∃ place : Fin N ↪ Fin (T+N), (∀ i, place (src i) = (fan i).castAdd N) ∧
      ∀ (host : A → Pr A (T+N) Q prime U) (label : P → A),
      (∀ f, host (label f) = embProg place label (body f)) →
      ∀ (scratch : Fin 3 ↪ Fin T),
      let saved := scratch.trans (Fin.castAddEmb N)
      let output := childReturnFan (dst.trans place)
      (∀ i j, saved i ≠ output j) →
      (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
      ∃ code : Pr A (T+N) Q prime U, ∀ x, let c := input x
      ∀ data u S, ParentStageWords (fun i => place (src (i.castAdd 2))) (src.trans place) c.cells data S →
      (∀ j, S.R (headers j) = nodeSeedWords c j) →
      (∀ j, S.L (bank j) = [] ∧ S.R (bank j) = []) →
      (∀ i, (S.L (saved i)).length+(S.R (saved i)).length ≤ 301*(c.cells*142080)+2) →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node) ∧
        (∃ y, packedChildOutput (c.w+1) c.cells data y ∧ RecordPayload (saved 0) (fun _ => blank) 0
          (fun k : Fin (c.cells*142080) => let p := finProdFinEquiv.symm k; y p.2.castSucc p.1) F) ∧
        ∀ j, F.L (bank j) = [] ∧ F.R (bank j) = [] := by
  obtain ⟨q,build⟩ := recursiveBandPackedRows U input blocks positive rows label active band
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,body,code,src,dst,seed,D,R,load,run⟩ := build room
  obtain ⟨rate,install⟩ := loadedBandRows (A := A) (T := T) input body code src dst seed _ load run
  let entry := rate+19*149*142080*(intervalSplitTapes+5)+3*4*301*142080+4*N+1
  let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
  let localRate := max 0 D+((entry+21 : ℕ) : ℝ)
  refine ⟨N,P,body,src,dst,localRate,max 0 R,?_,?_⟩
  · intro x c lam exponent gap
    exact cutoffNodeBudget_closed c (active x) (rows x) localRate (max 0 R) lam
      (add_nonneg (le_max_left ..) (Nat.cast_nonneg _)) (le_max_left ..) exponent gap
  intro fan fields bank headers
  obtain ⟨place,shared,_,compile⟩ := install fan fields
  refine ⟨place,shared,?_⟩
  intro host label installed
  obtain ⟨worker,execute⟩ := compile host label installed
  intro scratch saved output apart capacity
  let ports := returnedMergeBank saved output apart
  obtain ⟨merge,finish⟩ := placedChargedMergeReturn host ports capacity
  refine ⟨(worker.seq merge).seq (clearWorkTapes ((List.finRange N).map bank)),?_⟩
  intro x c data u S ready words fresh space
  let bound := 4*(301*(c.cells*142080)+2)+4
  have stock i : cleanupWeight (S.L (saved i)) (S.R (saved i)) ≤ bound := by
    have h := space i
    dsimp [bound,cleanupWeight]
    omega
  obtain ⟨v,E,n,bandRun,user,bill,y,out,act⟩ := execute x data u S ready words fresh
  have returned := ParentStageWords.returnFan (dst := dst.trans place) (F := E) (bank := Function.Embedding.refl (Fin (T+N))) out
  have pos : 0 < c.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos c.idlePositive (by decide))
  obtain ⟨z,G,m,ret,zu,result,_,_,paid⟩ := finish pos (fun row => y row.castSucc) v E
    ((returnedMergeBank_owners saved output apart) ▸ returned)
  rw [show ports 0 = saved 0 from returnedMergeBank_target ..] at result
  have combined := coverReturnCharge saved stock (t := n+m) (F := G)
    (price := rate*c.cells+(cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node+10*c.cells.size+22) + (19*(149*(c.cells*142080)*(intervalSplitTapes+5)+7)+13)) (by
      intro js nd inc
      have h := paid js nd (by
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl | rfl
        · rw [show ports 0 = saved 0 from returnedMergeBank_target ..]; exact inc 0
        · rw [show ports (mergeInnerPort 0) = saved 1 from returnedMergeBank_inner saved output apart 0]; exact inc 1
        · rw [show ports (mergeInnerPort 1) = saved 2 from returnedMergeBank_inner saved output apart 1]; exact inc 2)
      change m+tapeCharge cleanupWeight js G ≤ tapeCharge cleanupWeight js E+_ at h
      have h' := bill js nd
      change n+tapeCharge cleanupWeight js E ≤ tapeCharge cleanupWeight js S+_ at h'
      dsimp only [c] at *
      omega)
  let work := (List.finRange N).map bank
  have nd : work.Nodup := (List.nodup_finRange N).map bank.injective
  obtain ⟨last,same,erase⟩ := clearWorkTapes_exec host work nd z G
  let F := {G with L := fun j => if j ∈ work then [] else G.L j, R := fun j => if j ∈ work then [] else G.R j}
  have empty j (h : j ∈ work) : F.L j = [] ∧ F.R j = [] := by simp [F,h]
  have kept : saved 0 ∉ work := by
    intro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    have e := congrArg Fin.val eq
    change T+j.val = (scratch 0).val at e
    omega
  have initial : tapeCharge cleanupWeight work S = 4*N := by
    have eq := List.map_congr_left (l := work) (f := fun j => cleanupWeight (S.L j) (S.R j)) (g := fun _ => 4)
      (by intro j hj; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj; simp [cleanupWeight,(fresh k).1,(fresh k).2])
    unfold tapeCharge
    rw [eq,List.map_const',List.sum_replicate_nat]
    simp [work,Nat.mul_comm]
  have total := cleanupBound_clearBank work nd combined (Nat.le_refl (tapeCharge cleanupWeight work G+1))
    (F := F) empty (fun j => by by_cases h : j ∈ work <;> simp [F,h])
  rw [initial] at total
  refine ⟨last,F,_,(bandRun.seq ret).seq erase,same.trans (zu.trans user),?_,⟨y,act,?_⟩,?_⟩
  · intro js nd
    have h := total js nd
    have fits := mergedBandBudget c (active x) rate N D R
    apply h.trans
    apply Nat.add_le_add_left
    apply le_trans _ (cutoffTreeBudget_leaf_mono localRate (le_max_right 0 R) c.cutoff _ c.node)
    dsimp only [localRate,entry,bound,c] at fits ⊢
    omega
  · intro j
    simpa only [F,ite_eq_right kept] using result j
  · intro j
    exact empty _ (List.mem_map_of_mem (List.mem_finRange j))

end IntegerMultBounds.MathlibTM2.M6.BitNode
