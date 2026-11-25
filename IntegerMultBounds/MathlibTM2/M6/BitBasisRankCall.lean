module

public import IntegerMultBounds.MathlibTM2.M6.BitBasisBlockRestore
public import IntegerMultBounds.MathlibTM2.M6.BitInPlaceOwnerWords

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Materialize the child result for the outgoing basis scan. The child's
cleanup credit pays for its padding, so its budget occurs just once. -/
theorem basisRankReturn {P U : Type} {T Q V : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 6 ↪ Fin T) (middle : Pr P T Q prime U) (u : HS T Q prime U) (S : Stacks T prime)
    (x y : Fin V → ZMod 2) (price : ℕ)
    (inputL : S.L (r 0) = []) (inputR : S.R (r 0) = List.ofFn (fun k => SparseRoleCircuit.encode (x k)))
    (tmpL : S.L (r 3) = []) (tmpR : S.R (r 3) = []) (bufR : S.R (r 4) = [])
    (call : ∃ a D n, Exec body middle (mk u S) n (mk a D) ∧ a.user = u.user ∧
      CleanupBound S D n price ∧ RecordPayload (r 0) (fun _ => blank) 0 y D ∧
      ∀ j, j ≠ r 0 → D.L j = S.L j ∧ D.R j = S.R j) :
    ∃ z F n, Exec body (middle.seq (compactOwner (r 0) (r 3) (r 4))) (mk u S) n (mk z F) ∧
      z.user = u.user ∧ n ≤ price+14*V+23 ∧
      F.L = S.L ∧ F.R = Function.update S.R (r 0) (List.ofFn (fun k => SparseRoleCircuit.encode (y k))) := by
  obtain ⟨a,D,k,run,user,paid,payload,frame⟩ := call
  have stored : WordAtZero y (D.L (r 0)) (D.R (r 0)) := by
    intro j
    have h := payload j
    rwa [encodedOwnerCell,sub_zero] at h
  obtain ⟨z,uz,finish⟩ := compactOwner_exec body (r 0) (r 3) (r 4) (by simp [List.nodup_cons])
    y a D stored ((frame _ (by simp)).1.trans tmpL) ((frame _ (by simp)).2.trans tmpR)
    ((frame _ (by simp)).2.trans bufR)
  refine ⟨z,_,_,run.seq finish,uz.trans user,?_,?_,?_⟩
  · have bound := paid [r 0] (by simp)
    simp only [tapeCharge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,inputL,inputR,
      List.length_nil,List.length_ofFn,Nat.mul_zero,Nat.zero_add] at bound
    omega
  · funext j
    by_cases h : j = r 0
    · subst j; simp [inputL]
    · simpa only [Function.update_of_ne h] using (frame j h).1
  · funext j
    by_cases h : j = r 0
    · subst j; simp
    · simpa only [Function.update_of_ne h] using (frame j h).2

open RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

def parentRead {w V : ℕ} (v : Descriptor)
    (act : IntegerMultBounds.Swap.Shear.State (Fin 8) (ZMod (prime^w)) →
      IntegerMultBounds.Swap.Shear.State (Fin 8) (ZMod (prime^w)))
    (x y : Fin V → ZMod 2) : Prop :=
  ∀ (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH) (mid : Fin v.between) (post : Fin v.afterD)
    (idle : Fin 112 → ZMod (prime^w)) s,
    let addr := fun state =>
      let z := Fin.append (AffineFieldCoordinates.embed state) idle
      index (prime^w) v a row before (FlatCoordinateLayout.rank (fun k : Fin 64 => z (k.castAdd 64))).val mid
        (FlatCoordinateLayout.rank (fun k : Fin 64 => z (k.natAdd 64))).val post
    ext y (addr (act s)) = ext x (addr s)

open M8.Machine.Segments in
/-- Execute both certified basis scans around one charged interval call.
All three programs share the owner; the middle budget enters with coefficient one. -/
theorem parentPhaseMove (edge : ℕ × ℕ) (checked : Geometry.Moves.CheckedPair edge) :
    let lo := min (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let hi := max (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    ∃ (C : Matrix (Fin 8) (Fin 8) ℚ) (rev : CopyBasisPass C.adjugate) (fwd : CopyBasisPass C),
    let A := description _ rev.good
    let B := description _ fwd.good
    ∀ {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U) (r : Fin 6 ↪ Fin T)
      (ca : stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q) (cb : stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q)
      (pa : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T) (pb : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T),
    pa (segmentSource A) = r 1 → pb (segmentSource B) = r 1 →
    (∀ j, pa j ≠ r 0 ∧ pa j ≠ r 2) → (∀ j, pb j ≠ r 0 ∧ pb j ≠ r 2) →
    ∃ rate, ∀ (middle : Pr P T Q prime U) (v : Descriptor) (width : v.width = 64) (w price : ℕ),
    let M := prime^w
    let W := M^48*v.between*M^64*v.afterD
    let N := volume M v
    let bits := fun f : Fin N → ZMod 2 => List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (f k))
    ∀ (x : Fin N → ZMod 2) u S, 0 < W →
    S.L (r 0) = [] → S.R (r 0) = bits x → (S.R (r 5)).length = M^16*W →
    (∀ i : Fin 5, i ≠ 0 → S.R (r (i.castAdd 1)) = []) → S.L (r 3) = [] →
    (∀ j, S.L (pa j) = (basisHeaderStacks A w W).L j) →
    (∀ j, j ≠ segmentSource A → S.R (pa j) = (basisHeaderStacks A w W).R j) →
    (∀ j, S.L (pb j) = (basisHeaderStacks B w W).L j) →
    (∀ j, j ≠ segmentSource B → S.R (pb j) = (basisHeaderStacks B w W).R j) →
    (∀ loaded a, let D := {S with R := Function.update S.R (r 0) (bits loaded)}
      ∃ moved b E k, parentRead (w := w) v (IntegerMultBounds.Swap.Shear.run (intervalSwaps lo hi)) loaded moved ∧
        Exec body middle (mk a D) k (mk b E) ∧ b.user = a.user ∧ CleanupBound D E k price ∧
        RecordPayload (r 0) (fun _ => blank) 0 moved E ∧ ∀ j, j ≠ r 0 → E.L j = D.L j ∧ E.R j = D.R j) →
    ∃ y z F n, parentRead (w := w) v (AffineFieldProgram.run (selectedWord w edge)) x y ∧
      Exec body (((basisScan A ca r pa).seq (middle.seq (compactOwner (r 0) (r 3) (r 4)))).seq
        (basisScan B cb r pb)) (mk u S) n (mk z F) ∧ z.user = u.user ∧ n ≤ price+rate*N+31 ∧
      F.L = S.L ∧ F.R = Function.update S.R (r 0) (bits y) := by
  intro lo hi
  obtain ⟨C,shape,rev,fwd⟩ := modular_move_profile.choose_spec.1 edge checked
  refine ⟨C,rev,fwd,?_⟩
  intro A B P U T Q body r ca cb pa pb sa sb oa ob
  obtain ⟨ra,enter⟩ := parentBasisScan _ rev body r ca pa sa oa
  obtain ⟨rb,leave⟩ := parentBasisScan _ fwd body r cb pb sb ob
  refine ⟨ra+14+rb,?_⟩
  intro middle v width w price M W N bits x u S pos origin input count empty tmp al ar bl br child
  obtain ⟨loaded,pre,start⟩ := enter v width w pos x
  obtain ⟨a,n,ua,billA,runA⟩ := start u S input count empty al ar
  let D := {S with R := Function.update S.R (r 0) (bits loaded)}
  obtain ⟨moved,b,E,k,swap,run,user,paid,stored,frame⟩ := child loaded a
  obtain ⟨b,G,m,runM,ub,billM,left,right⟩ := basisRankReturn body r middle a D loaded moved price origin
    (Function.update_self ..) tmp (by simpa [D] using empty 3 (by decide)) (by simpa [D] using empty 4 (by decide))
    ⟨b,E,k,run,user,paid,stored,frame⟩
  have returned : G.R = Function.update S.R (r 0) (bits moved) := by simpa only [D,Function.update_idem] using right
  obtain ⟨y,post,finish⟩ := leave v width w pos moved
  obtain ⟨z,l,uz,billB,runB⟩ := finish b G (by rw [returned,Function.update_self]) (by simpa [returned] using count)
    (fun i ne => by
      have off : r (i.castAdd 1) ≠ r 0 := r.injective.ne (fun h => ne (Fin.ext (congrArg (fun j : Fin 6 => j.val) h)))
      simpa only [returned,Function.update_of_ne off] using empty i ne)
    (fun j => (congrFun left _).trans (bl j)) (fun j ne => by simpa [returned,(ob j).1] using br j ne)
  refine ⟨y,z,_,_,?_,(runA.seq runM).seq runB,uz.trans (ub.trans ua),?_,left,?_⟩
  · intro a row before mid after idle s
    simp only [selectedWord,selectedRaw,shape,rationalMoveWord_run]
    exact (post a row before mid after idle _).trans ((swap a row before mid after idle _).trans
      (pre a row before mid after idle s))
  · change n ≤ ra*N+4 at billA
    change m ≤ price+14*N+23 at billM
    change l ≤ rb*N+4 at billB
    simp only [Nat.add_mul]
    omega
  · rw [returned,Function.update_idem]

end IntegerMultBounds.MathlibTM2.M6.BitNode
