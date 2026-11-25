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
theorem installedPhaseMove (edge : ℕ × ℕ) (checked : Geometry.Moves.CheckedPair edge) :
    let lo := min (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let hi := max (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    ∃ capacity, ∀ {t : ℕ} (slot : Fin t), ∃ (H : ℕ) (owner : Fin H) (ports : Fin t ↪ Fin H), ports slot = owner ∧
    ∀ {P U : Type} {Q : ℕ}, capacity ≤ Q → ∀ (table : P → Pr P t Q prime U) (middle : Pr P t Q prime U),
    let body := fun p => embProg ports id (table p)
    ∃ rate code, ∀ (v : Descriptor) (width : v.width = 64) (w V price : ℕ)
      (size : volume (prime^w) v = V) (seed : Stacks t prime),
    let M := prime^w
    let W := M^48*v.between*M^64*v.afterD
    let N := volume M v
    let bits := fun f : Fin N → ZMod 2 => List.ofFn (fun k => SparseRoleCircuit.encode (a := prime) (f k))
    0 < W → ∃ prepared : Stacks H prime, prepared.L owner = [] ∧ prepared.R owner = [] ∧
    ((∀ (x : Fin V → ZMod 2) u D, RecordPayload owner (fun _ => blank) 0 x D →
      (∀ j, j ≠ slot → D.L (ports j) = seed.L j ∧ D.R (ports j) = seed.R j) →
      ∃ moved b E k, parentRead (w := w) v (Swap.Shear.run (intervalSwaps lo hi)) x moved ∧
        Exec body (embProg ports id middle) (mk u D) k (mk b E) ∧ b.user = u.user ∧
        CleanupBound D E k price ∧ RecordPayload owner (fun _ => blank) 0 moved E ∧
        ∀ j, j ≠ owner → E.L j = D.L j ∧ E.R j = D.R j) →
      ∀ x u (S : Stacks H prime), S.L = prepared.L → S.R = Function.update prepared.R owner (bits x) →
      ∃ y z F n, parentRead v (AffineFieldProgram.run (selectedWord w edge)) x y ∧
        Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ n ≤ price+rate*N+31 ∧
        F.L = S.L ∧ F.R = Function.update S.R owner (bits y)) := by
  intro lo hi
  obtain ⟨C,rev,fwd,assemble⟩ := parentPhaseMove edge checked
  let A := description _ rev.good
  let B := description _ fwd.good
  refine ⟨max (stateCount (FlatCoordinateCleanSchedule.program A)) (stateCount (FlatCoordinateCleanSchedule.program B)),?_⟩
  intro t slot
  obtain ⟨r,pa,pb,ports,sa,sb,shared,oa,ob,workspace⟩ :=
    phaseWorkspace (segmentSource A) (segmentSource B) slot
  refine ⟨_,r 0,ports,shared,?_⟩
  intro P U Q cap table middle body
  obtain ⟨rate,run⟩ := assemble body r (le_trans (le_max_left ..) cap) (le_trans (le_max_right ..) cap)
    pa pb sa sb oa ob
  refine ⟨rate,(((basisScan A (le_trans (le_max_left ..) cap) r pa).seq ((embProg ports id middle).seq (compactOwner (r 0) (r 3) (r 4)))).seq (basisScan B (le_trans (le_max_right ..) cap) r pb)),?_⟩
  intro v width w V price size seed M W N bits pos
  let base : Stacks 6 prime := ⟨[],[],fun _ => [],![[],[],[],[],[],List.replicate (M^16*W) blank]⟩
  obtain ⟨S,view,la,ra,lb,rb,ready⟩ := workspace base (basisHeaderStacks A w W) (basisHeaderStacks B w W)
    seed (by simp [base,basisHeaderStacks,segmentSource]) (by simp [base,basisHeaderStacks,segmentSource])
  have left (j : Fin 6) : S.L (r j) = base.L j := congrArg (fun D : Stacks 6 prime => D.L j) view
  have right (j : Fin 6) : S.R (r j) = base.R j := congrArg (fun D : Stacks 6 prime => D.R j) view
  refine ⟨S,left 0,right 0,?_⟩
  intro worker x u D leftEq rightEq
  have privateR (j : Fin _) (ne : j ≠ r 0) : D.R j = S.R j := by
    rw [rightEq,Function.update_of_ne ne]
  apply run (embProg ports id middle) v width w price x u D pos
    (by rw [leftEq,left]) (by rw [rightEq,Function.update_self])
    (by rw [privateR _ (r.injective.ne (by decide)),right]; simp [base,M,W]) (by
      intro i ne
      have apart : i.castAdd 1 ≠ (0 : Fin 6) := fun eq => ne (Fin.ext (congrArg (fun j : Fin 6 => j.val) eq))
      rw [privateR _ (r.injective.ne apart), right]
      fin_cases i <;> first | contradiction | rfl) (by rw [leftEq,left])
    (fun j => leftEq ▸ la j) (fun j h => (privateR _ (oa j).1).trans (ra j h))
    (fun j => leftEq ▸ lb j) (fun j h => (privateR _ (ob j).1).trans (rb j h))
  apply basisLoadedCall body _ v ports slot (r 0) shared _ size price seed D (by rw [leftEq,left])
    (fun j h => ⟨leftEq ▸ (ready j h).1,(privateR _ (shared ▸ ports.injective.ne h)).trans (ready j h).2⟩)
  simpa only [shared] using worker

end IntegerMultBounds.MathlibTM2.M6.BitNode
