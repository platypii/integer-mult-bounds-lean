module

public import IntegerMultBounds.MathlibTM2.M6.BitLoadedBandRows
public import IntegerMultBounds.MathlibTM2.M6.BitHeaderRowCall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- The initialized first-band machine supplies the packed-row branch of
width induction, with the local coefficient enlarged to pay for its entry. -/
theorem firstBandHeaderRows {A U : Type} {T : ℕ} (blocks : ℕ) :
    let Band := {c : CutoffNodeInput // c.root.Positive ∧ 142080^(c.depth+1) ∣ c.root.rows ∧
      c.root.beforeH = blocks*prime^(64*c.root.width) ∧ c.cutoff < c.node.width ∧ 49*(c.w+1) ≤ 64*c.cutoff}
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (body : P → Pr P N Q prime U) (src dst : Fin (142081+2) ↪ Fin N) (D R : ℝ),
    1 ≤ D ∧ ∀ (fan : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T),
    let bank := Fin.natAddEmb T (m := N)
    ∃ place : Fin N ↪ Fin (T+N), (∀ i, place (src i) = (fan i).castAdd N) ∧
    ∀ (host : A → Pr A (T+N) Q prime U) (label : P → A),
      (∀ f, host (label f) = embProg place label (body f)) →
      ∃ code, ∀ (cmp : Fin 10 ↪ Fin (T+N)) (x : Band), let c := x.val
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
  obtain ⟨rate,install⟩ := loadedBandRows (A := A) (T := T) input body worker src dst seed _ load run
  let localRate := max 0 L+((rate+21 : ℕ) : ℝ)
  have pos : 0 ≤ localRate := add_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  refine ⟨N,P,body,src,dst,localRate+1,R,by linarith,?_⟩
  intro fan fields bank
  obtain ⟨place,shared,compile⟩ := install fan fields
  refine ⟨place,shared,?_⟩
  intro host label installed
  obtain ⟨code,exec⟩ := compile host label installed
  refine ⟨code,?_⟩
  intro cmp x c data u S vacant rows words _ _ _
  obtain ⟨z,F,n,h,user,paid,out⟩ := exec x data u S rows words (fun j => vacant _ ⟨j,rfl⟩)
  refine ⟨z,F,n,h,user,?_,out⟩
  intro js nd
  apply (paid js nd).trans
  apply Nat.add_le_add_left
  rw [add_sub_cancel_right]
  let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
  have fits := cutoffRecordEntry_le c rate _ L localRate R x.property.2.2.2.1 le_rfl le_rfl
  have size : c.cells.size ≤ c.cells := Nat.size_le.mpr Nat.lt_two_pow_self
  change rate*c.cells+(cutoffTreeBudget L R c.cutoff (c.depth-c.path.length) c.node+10*c.cells.size+22) ≤ _
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
