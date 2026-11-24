module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandSupplier
public import IntegerMultBounds.MathlibTM2.M6.BitSuspendedMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Install a recursive dispatch and its frame procedures on the same physical
bank. The wider program receives a framed call that packs the child, re-enters
this dispatch and returns the payload before restoring the saved tapes. -/
theorem installRecursiveFrame {T Q k : ℕ} {P U : Type} (ports : Fin k ↪ Fin T) (cmp : Fin 10 ↪ Fin T) :
    let Label := (Fin k × Bool) ⊕ Option P
    let Prog := Pr Label T Q prime U
    ∀ (pack unpack band : Prog) (wide : Prog → Prog) (workers : P → Prog),
    let dispatch : Label := .inr none
    let child := (pack.seq (.call dispatch)).seq unpack
    let slots := frameSlots ports
    ∃ (host : Label → Prog) (framed : Prog),
      host dispatch = recursiveBandDispatch cmp (wide framed) band ∧
      (∀ p, host (.inr (some p)) = workers p) ∧
      ∀ (payload : Fin T), payload ∉ slots → ∀ (v : HS T Q prime U) (S : Stacks T prime)
        {N : ℕ} (y : Fin N → ZMod 2) (price : ℕ) (keep : Fin T → Prop),
        (∀ u : HS T Q prime U, ∃ a F m, Exec host child (mk u (clearSlots slots S)) m (mk a F) ∧
          a.user = u.user ∧ CleanupBound (clearSlots slots S) F m price ∧
          RecordPayload payload (fun _ => blank) 0 y F ∧
          ∀ j, keep j → j ∉ slots → F.L j = S.L j ∧ F.R j = S.R j) →
        ∃ z F n, Exec host framed (mk v S) n (mk z F) ∧ z.user = v.user ∧
          CleanupBound S F n (price+4*slots.length+1+
            (prime+8)*(slots.map (fun j => (S.L j).length+(S.R j).length+2)).sum) ∧
          RecordPayload payload (fun _ => blank) 0 y F ∧
          ∀ j, j ∈ slots ∨ keep j → F.L j = S.L j ∧ F.R j = S.R j := by
  intro Label Prog pack unpack band wide workers dispatch child slots
  let cleared := child.seq (clearWorkTapes slots)
  let framed := bankEntry cleared k le_rfl
  let work := fun p => Option.elim p (recursiveBandDispatch cmp (wide framed) band) workers
  let host := bankTable ports cleared work
  have chain : SuspendedBank host cleared slots framed := by
    simpa [slots,frameSlots,host,List.map_reverse,framed] using bankTable_installed ports cleared work k le_rfl
  have nd : slots.Nodup := by simpa [slots,frameSlots] using (List.nodup_finRange _).map ports.injective
  exact ⟨host,framed,rfl,fun _ => rfl,fun payload external v S _ y price keep =>
    suspendedMove_run host child framed slots nd chain payload external v S y price keep⟩

/-- Compose the two conversions with a recursive call on the cleared bank.
The return conversion sees both the prepared child state and its result. -/
theorem recursiveFrameChild {T Q : ℕ} {P U : Type} (host : P → Pr P T Q prime U) (entry : P)
    (pack unpack : Pr P T Q prime U) (ready : Stacks T prime → Prop)
    (result : Stacks T prime → Stacks T prime → Prop) (post : Stacks T prime → Prop)
    (packCost childCost unpackCost : ℕ) (S : Stacks T prime)
    (prepare : ∀ u, ∃ v D n, Exec host pack (mk u S) n (mk v D) ∧ v.user = u.user ∧
      CleanupBound S D n packCost ∧ ready D)
    (child : ∀ v D, ready D → ∃ z F n, Exec host (.call entry) (mk v D) n (mk z F) ∧
      z.user = v.user ∧ CleanupBound D F n childCost ∧ result D F)
    (finish : ∀ D F, ready D → result D F → ∀ z, ∃ a G n, Exec host unpack (mk z F) n (mk a G) ∧
      a.user = z.user ∧ CleanupBound F G n unpackCost ∧ post G) :
    ∀ u, ∃ a G n, Exec host ((pack.seq (.call entry)).seq unpack) (mk u S) n (mk a G) ∧
      a.user = u.user ∧ CleanupBound S G n (packCost+childCost+unpackCost) ∧ post G := by
  intro u
  obtain ⟨v,D,l,first,same,setup,prepared⟩ := prepare u
  obtain ⟨z,F,m,run,user,cost,out⟩ := child v D prepared
  obtain ⟨a,G,n,last,returned,cleanup,done⟩ := finish D F prepared out z
  exact ⟨a,G,_,(first.seq run).seq last,returned.trans (user.trans same),(setup.seq cost).seq cleanup,done⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
