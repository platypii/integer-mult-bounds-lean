module

public import IntegerMultBounds.MathlibTM2.M6.BitLoadedBandRows
public import IntegerMultBounds.MathlibTM2.M6.BitHeaderRowCall
public import IntegerMultBounds.MathlibTM2.Host.StateTransport

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- The initialized first-band machine supplies the packed-row branch of
width induction, with the local coefficient enlarged to pay for its entry. -/
theorem firstBandHeaderRows {U : Type} {T : ℕ} (blocks : ℕ) :
    let Band := {c : CutoffNodeInput // c.root.Positive ∧ 142080^(c.depth+1) ∣ c.root.rows ∧
      c.root.beforeH = blocks*prime^(64*c.root.width) ∧ c.cutoff < c.node.width ∧ 49*(c.w+1) ≤ 64*c.cutoff}
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (body : P → Pr P N Q prime U) (src dst : Fin (142081+2) ↪ Fin N) (D R : ℝ),
    1 ≤ D ∧ ∀ (fan : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T),
    let bank := Fin.natAddEmb T (m := N)
    ∃ place : Fin N ↪ Fin (T+N), (∀ i, place (src i) = (fan i).castAdd N) ∧
    (∀ j, (∀ i, src i ≠ j) → place j = bank j) ∧
    ∀ {A : Type} (label : P → A), ∃ code : Pr A (T+N) Q prime U, ∀ host : A → Pr A (T+N) Q prime U,
      (∀ f, host (label f) = stateMapProg id id label (embProg place id (body f))) →
      ∀ (cmp : Fin 10 ↪ Fin (T+N)) (x : Band), let c := x.val
        HeaderRowRun host code (src.trans place) (dst.trans place) (fun j => (fields j).castAdd N)
          cmp (Set.range bank) c (cutoffTreeBudget (D-1) R c.cutoff (c.depth-c.path.length) c.node) := by
  intro Band
  let input (x : Band) := x.val
  obtain ⟨q,build⟩ := recursiveBandPackedRows U input (fun _ => blocks) (fun x => x.property.1)
    (fun x => x.property.2.1) (fun x => x.property.2.2.1) (fun x => x.property.2.2.2.1)
    (fun x => x.property.2.2.2.2)
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,body,worker,src,dst,seed,L,R,load,run⟩ := build room
  obtain ⟨rate,install⟩ := loadedBandRows (A := P) (T := T) input body worker src dst seed _ load run
  let localRate := max 0 L+((rate+21 : ℕ) : ℝ)
  have pos : 0 ≤ localRate := add_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  refine ⟨N,P,body,src,dst,localRate+1,R,by linarith,?_⟩
  intro fan fields bank
  obtain ⟨place,shared,privateAt,compile⟩ := install fan fields
  refine ⟨place,shared,privateAt,?_⟩
  let table := fun f => embProg place id (body f)
  obtain ⟨code,exec⟩ := compile table id (fun _ => rfl)
  intro A label
  refine ⟨stateMapProg id id label code,?_⟩
  intro host installed cmp x c data u S vacant rows words _ _ _
  obtain ⟨z,F,n,h,user,paid,out⟩ := exec x data u S rows words (fun j => vacant _ ⟨j,rfl⟩)
  have lift := stateMap_exec id id (fun _ => rfl) label (body' := host) (fun f => installed f) h
  refine ⟨z,F,n,lift,user,?_,out⟩
  intro js nd
  apply (paid js nd).trans
  apply Nat.add_le_add_left
  rw [add_sub_cancel_right]
  let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
  have fits := cutoffRecordEntry_le c rate _ L localRate R x.property.2.2.2.1 le_rfl le_rfl
  have size : c.cells.size ≤ c.cells := Nat.size_le.mpr Nat.lt_two_pow_self
  change rate*c.cells+(cutoffTreeBudget L R c.cutoff (c.depth-c.path.length) c.node+10*c.cells.size+22) ≤ _
  omega

/-- Install the concrete first-band machine and the wide worker on a single
recursive label table. Only the wide execution is required of the caller. -/
theorem installedHeaderRowDispatch {U K : Type} {T : ℕ} (blocks : ℕ) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (minLocal minLeaf : ℝ),
    ∀ (fan : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin (T+N)),
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    ∃ dst : Fin (142081+2) ↪ Fin (T+N),
    (∀ j : Fin T, (∀ i, fan i ≠ j) → ∀ k, dst k ≠ j.castAdd N) ∧
    ∀ (wide : Prog) (workers : K → Prog),
    ∃ host : Label → Prog,
    (∀ k, host (some (.inr k)) = workers k) ∧
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R →
    let valid := fun p : CutoffNodeInput => p.root.Positive ∧ 142080^(p.depth+1) ∣ p.root.rows ∧
      p.root.beforeH = blocks*prime^(64*p.root.width) ∧ p.cutoff < p.node.width
    let run := fun code => HeaderRowRun host code (fan.trans (Fin.castAddEmb N)) dst
      (fun j => (fields j).castAdd N) cmp (Set.range (Fin.natAddEmb T (m := N)))
    let budget := fun p : CutoffNodeInput => cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node
    (∀ c : CutoffNodeInput, valid c → 49*(c.w+1) ≤ 64*c.cutoff → run (.call none) c (budget c)) ∧
    ((∀ p : CutoffNodeInput, valid p → 64*p.cutoff < 49*(p.w+1) →
      (∀ i (c : CutoffNodeInput), c.node = scheduledChild prime p.node i → c.root = p.root → c.depth = p.depth →
        c.path = p.path++[i] → c.cutoff = p.cutoff → c.cutoff < c.node.width → run (.call none) c
          (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i))) →
      run wide p (⌊(D-1)*((RecursiveInterchangeLayout.volume prime p.node : ℝ)*
        (p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊ + ∑ i : Fin nodeChildren5.length,
          cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i))) →
    ∀ p, valid p → run (.call none) p (budget p)) := by
  obtain ⟨q,build⟩ := firstBandHeaderRows (U := U) (T := T) blocks
  refine ⟨q,?_⟩
  intro Q enough
  obtain ⟨N,P,body,src,dst,minLocal,minLeaf,room,install⟩ := build enough
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro fan fields cmp Label Prog
  obtain ⟨place,shared,privateAt,compile⟩ := install fan fields
  let label : P → Label := fun f => some (.inl f)
  obtain ⟨band,base⟩ := compile label
  refine ⟨dst.trans place,?_,?_⟩
  · intro j off k eq
    by_cases hit : ∃ i, src i = dst k
    · obtain ⟨i,hi⟩ := hit
      change place (dst k) = _ at eq
      rw [← hi,shared] at eq
      exact off i ((Fin.castAddEmb N).injective eq)
    · change place (dst k) = _ at eq
      rw [privateAt _ (not_exists.mp hit)] at eq
      have h := congrArg Fin.val eq
      change T+(dst k).val = j.val at h
      omega
  intro wide workers
  let host : Label → Prog
    | none => recursiveBandDispatch cmp wide band
    | some (.inl f) => stateMapProg id id label (embProg place id (body f))
    | some (.inr k) => workers k
  have ports : src.trans place = fan.trans (Fin.castAddEmb N) := by apply DFunLike.ext; intro i; exact shared i
  refine ⟨host,fun _ => rfl,?_⟩
  intro D R localRoom leafRoom valid run budget
  have bandRun (c : CutoffNodeInput) (ok : valid c) (fits : 49*(c.w+1) ≤ 64*c.cutoff) :
      run band c (cutoffTreeBudget (D-1) R c.cutoff (c.depth-c.path.length) c.node) := by
    dsimp only [run]
    rw [← ports]
    intro data u S free rows words clock cut empty
    obtain ⟨z,F,n,h,user,paid,out⟩ := base host (fun _ => rfl) cmp
      ⟨c,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,fits⟩ data u S free rows words clock cut empty
    refine ⟨z,F,n,h,user,?_,out⟩
    intro js nd
    apply (paid js nd).trans
    apply Nat.add_le_add_left
    let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
    exact (treeLocal_mono (sub_le_sub_right localRoom 1) minLeaf _ _ _).trans
      (cutoffTreeBudget_leaf_mono _ leafRoom _ _ _)
  refine ⟨?_,fun step => headerRowDispatch host none _ _ _ cmp _ wide band rfl D R (room.trans localRoom)
    blocks bandRun step⟩
  intro c ok fits data u S free rows words clock cut empty
  let price := cutoffTreeBudget (D-1) R c.cutoff (c.depth-c.path.length) c.node
  obtain ⟨z,F,n,exec,user,paid,out⟩ := dispatchRecursiveBand host cmp wide band c u S clock cut empty
    (fun F => ∃ y, ParentStageWords (fun i => (dst.trans place) (i.castAdd 2)) (dst.trans place) c.cells y F ∧
      packedChildOutput (c.w+1) c.cells data y) price (by
      intro v same
      rw [ite_eq_left fits]
      obtain ⟨z,F,n,h,user,paid,out⟩ := bandRun c ok fits data v S free rows words clock cut empty
      exact ⟨z,F,n,h,user.trans same,paid,out⟩)
  refine ⟨z,F,n+2,Exec.call (f := none) exec,user,?_,out⟩
  intro js nd
  have h := paid js nd
  have localBudget := recursiveDispatchFee_le c
  let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
  let scale := (RecursiveInterchangeLayout.volume prime c.node : ℝ)*(c.node.width : ℝ)^M8.Machine.BudgetBound.tau
  have pos : 0 ≤ scale := by dsimp [scale]; positivity
  have coeff := room.trans localRoom
  have root : ⌊(D-1)*scale⌋₊+(10000*c.cells+2) ≤ ⌊D*scale⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    have fee : (10000*c.cells+2 : ℕ) ≤ ⌊scale⌋₊ := localBudget
    have h := (Nat.cast_le (α := ℝ)).mpr fee
    linarith [h.trans (Nat.floor_le pos),Nat.floor_le (mul_nonneg (sub_nonneg.mpr coeff) pos)]
  have children := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin nodeChildren5.length) _ => treeLocal_mono
    (sub_le_self D zero_le_one) R c.cutoff (c.depth-(c.path.length+1)) (scheduledChild prime c.node i))
  dsimp only [price] at h
  dsimp only [budget]
  rw [c.remainingDepth_eq ok.2.2.2,cutoffTreeBudget,ite_eq_left ok.2.2.2] at h ⊢
  dsimp only [scale] at root
  omega


end IntegerMultBounds.MathlibTM2.M6.BitNode
