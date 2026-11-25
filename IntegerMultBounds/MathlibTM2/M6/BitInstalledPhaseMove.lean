module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseWorkspace
public import IntegerMultBounds.MathlibTM2.M6.BitRoutedRankCall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Install a routed interval procedure between the two edge-specific basis
passes. The machine and tape placement are fixed before the input width. -/
theorem installedPhaseMove (edge : ℕ × ℕ) (checked : Geometry.Moves.CheckedPair edge)
    {t : ℕ} (slot : Fin t) :
    let lo := min (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let hi := max (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    ∃ (H capacity : ℕ) (owner : Fin H) (ports : Fin t ↪ Fin H), ports slot = owner ∧
    ∀ {P U : Type} {Q : ℕ}, capacity ≤ Q → ∀ (table : P → Pr P t Q prime U) (middle : Pr P t Q prime U),
    let body := fun p => embProg ports id (table p)
    ∃ rate code, ∀ (v : Descriptor) (width : v.width = 64) (w V price : ℕ)
      (size : volume (prime^w) v = V) (seed : Stacks t prime),
    let M := prime^w
    let W := M^48*v.between*M^64*v.afterD
    let N := volume M v
    let bits := fun f : Fin N → ZMod 2 => List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (f k))
    (∀ (x : Fin V → ZMod 2) u D, RecordPayload owner (fun _ => blank) 0 x D →
      (∀ j, j ≠ slot → D.L (ports j) = seed.L j ∧ D.R (ports j) = seed.R j) →
      ∃ moved b E k, parentRead (w := w) v (Swap.Shear.run (intervalSwaps lo hi)) x moved ∧
        Exec body (embProg ports id middle) (mk u D) k (mk b E) ∧ b.user = u.user ∧
        CleanupBound D E k price ∧ RecordPayload owner (fun _ => blank) 0 moved E ∧
        ∀ j, j ≠ owner → E.L j = D.L j ∧ E.R j = D.R j) →
    ∀ x, 0 < W → ∃ S : Stacks H prime, S.L owner = [] ∧ S.R owner = bits x ∧
      ∀ u, ∃ y z F n, parentRead v (AffineFieldProgram.run (selectedWord w edge)) x y ∧
        Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ n ≤ price+rate*N+31 ∧
        F.L = S.L ∧ F.R = Function.update S.R owner (bits y) := by
  intro lo hi
  obtain ⟨C,rev,fwd,assemble⟩ := parentPhaseMove edge checked
  let A := description _ rev.good
  let B := description _ fwd.good
  obtain ⟨r,pa,pb,ports,sa,sb,shared,oa,ob,workspace⟩ :=
    phaseWorkspace (segmentSource A) (segmentSource B) slot
  refine ⟨_,max (stateCount (FlatCoordinateCleanSchedule.program A)) (stateCount (FlatCoordinateCleanSchedule.program B)),
    r 0,ports,shared,?_⟩
  intro P U Q cap table middle body
  obtain ⟨rate,run⟩ := assemble body r (le_trans (le_max_left ..) cap) (le_trans (le_max_right ..) cap)
    pa pb sa sb oa ob
  refine ⟨rate,(((basisScan A (le_trans (le_max_left ..) cap) r pa).seq ((embProg ports id middle).seq (compactOwner (r 0) (r 3) (r 4)))).seq (basisScan B (le_trans (le_max_right ..) cap) r pb)),?_⟩
  intro v width w V price size seed M W N bits worker x pos
  let base : Stacks 6 prime := ⟨[],[],fun _ => [],![bits x,[],[],[],[],List.replicate (M^16*W) blank]⟩
  obtain ⟨S,view,la,ra,lb,rb,ready⟩ := workspace base (basisHeaderStacks A w W) (basisHeaderStacks B w W)
    seed (by simp [base,basisHeaderStacks,segmentSource]) (by simp [base,basisHeaderStacks,segmentSource])
  have left (j : Fin 6) : S.L (r j) = base.L j := congrArg (fun D : Stacks 6 prime => D.L j) view
  have right (j : Fin 6) : S.R (r j) = base.R j := congrArg (fun D : Stacks 6 prime => D.R j) view
  refine ⟨S,left 0,right 0,?_⟩
  intro u
  apply run (embProg ports id middle) v width w price x u S pos (left 0) (right 0)
    (by rw [right]; simp [base,M,W]) (by
      intro i ne
      rw [right]
      fin_cases i <;> first | contradiction | rfl) (left 3) la ra lb rb
  apply basisLoadedCall body _ v ports slot (r 0) shared _ size price seed S (left 0) ready
  simpa only [shared] using worker

end IntegerMultBounds.MathlibTM2.M6.BitNode
