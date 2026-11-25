module

public import IntegerMultBounds.MathlibTM2.M6.BitLoadedIntervalEntry
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedHelperRows

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout Certificates.PR589.Nine
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Assemble an active inherited row directly at the physical addresses of its
two fields. All stages and idle windows use the same seven caller words. -/
theorem activeIntervalNode {Config U : Type} :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∀ (lane : Config → Descriptor) (atom : Config → ℕ) (cut : Config → List (Fin (prime+4))),
    ∀ width : ∀ c, (lane c).width = 64*atom c,
    let V := fun c => volume prime (lane c)
    (∀ c, 0 < V c) →
    let headers := fun c => intervalSeedWords (lane c) (cut c)
    let reads := fun c (piece : Piece) (x y : Fin 142081 → Fin (V c) → ZMod 2) =>
      ∀ j, let addr := fun z => inheritedWindowAddress (lane c) (atom c) (width c) j (windowState (atom c) z)
        readRoles addr y = piece.run (readRoles addr x)
    ∀ sweepCost idleCost : Config → Fin 9 → ℕ,
    (∀ i, ∃ (P : Type) (T : ℕ) (body : P → Pr P T Q prime U), ∃ code src dst, ∃ seed : Config → Stacks T prime,
      LoadsPackedSeed headers V seed ∧
      ∀ c, PackedPieceHandoffWithCharge cleanupWeight (V c) (reads c (.stage i)) body code src dst (seed c) (sweepCost c i)) →
    (∀ i, ∃ (P : Type) (T : ℕ) (body : P → Pr P T Q prime U), ∃ code src dst, ∃ seed : Config → Stacks T prime,
      LoadsPackedSeed headers V seed ∧
      ∀ c, PackedPieceHandoffWithCharge cleanupWeight (V c) (reads c (.remainder i.val)) body code src dst (seed c) (idleCost c i)) →
    ∃ (C N : ℕ) (P : Type) (table : P → Pr P (72+N) Q prime U) (entry : P),
      ∀ c a W, IntervalWorkerExec table entry (lane c) a W
        ((∑ i, sweepCost c i)+(∑ i, idleCost c i)+C*V c) (cut c) := by
  obtain ⟨states,compile⟩ := assembledFlatNodeFamilyWithSeed (U := U) (Config := Config)
  refine ⟨states,?_⟩
  intro Q fits capacity lane atom cut width V positive headers reads sweepCost idleCost sweeps windows
  obtain ⟨rate,assemble⟩ := compile fits
  let spectators := fun c => CopyChildLayout.spectators (lane c)
  have size c : (prime^(atom c))^128*spectators c = V c := by
    dsimp only [spectators,V,volume,CopyChildLayout.spectators]
    rw [width c,Nat.mul_comm 64,pow_mul]
    ring
  let place := fun c => (packedChildPosition (lane c) rfl).symm
  let valid := fun {T} (seed : Config → Stacks T prime) => LoadsPackedSeed headers V seed
  have join := assemble (@valid) (LoadsPackedSeed.fixed headers V positive)
    (fun _ _ => LoadsPackedSeed.join) atom spectators V size positive place sweepCost idleCost
  have address c : inheritedWindowAddress (lane c) (atom c) (width c) =
      fun j s => place c ((flatWindowEquiv (atom c) (spectators c) (s,j)).cast (size c)) := by
    funext j s
    exact (inheritedWindow_cell (lane c) (atom c) (width c) (size c) s j).symm
  dsimp only [reads] at sweeps windows
  simp only [address] at sweeps windows
  obtain ⟨P,T,body,code,src,dst,seed,load,run⟩ := join sweeps windows
  let bill := fun c => (∑ i, sweepCost c i)+(∑ i, idleCost c i)+rate*V c+2
  have row c : PackedPieceHandoffWithCharge cleanupWeight (V c)
      (fun x y => ∀ r : Fin 142080, y r.castSucc =
        Shared50RecursiveNodeRows.transpose (one_dvd (lane c).rows) (x r.castSucc))
      body code src dst (seed c) (bill c) := by
    intro x u S stored free
    obtain ⟨z,F,n,y,exec,paid,same,out,effect⟩ := run c x u S stored free
    refine ⟨z,F,n,y,exec,paid,same,out,?_⟩
    intro r
    funext j
    have eq := congrFun (effect r (lane c) (width c) rfl) j
    simpa only [place,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,
      Function.comp_apply,Equiv.symm_apply_apply] using eq
  obtain ⟨C,table,dispatch⟩ := loadedDescriptorIntervalEntry capacity lane cut bill seed load positive row
  refine ⟨rate+C+2,_,_,table,none,?_⟩
  intro c a W word u S radix suffix unit clock cutoff input fields left spare blank
  obtain ⟨z,F,n,exec,paid,same,out,frame⟩ := dispatch c a W word u S radix suffix unit clock cutoff input fields left spare blank
  refine ⟨z,F,n,exec,?_,same,out,frame⟩
  intro js unique
  specialize paid js unique
  have live := positive c
  dsimp only [bill] at paid
  change _ ≤ _+((∑ i, sweepCost c i)+(∑ i, idleCost c i)+(rate+C+2)*V c)
  simp only [Nat.add_mul]
  change n+_ ≤ _+((∑ i, sweepCost c i)+(∑ i, idleCost c i)+rate*V c+2+C*V c) at paid
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
