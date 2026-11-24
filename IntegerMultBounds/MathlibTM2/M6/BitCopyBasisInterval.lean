module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseMovePlacement

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Both certified basis programs and an interval worker share the helper
payload. Charge the extra stock at child entry to the first basis pass. -/
theorem copyBasisInterval {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (middle : Pr P T Q prime U) (life : Copy.Lifecycle) (scheduled : life ∈ Copy.lifecycles) :
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)), ∀
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T),
      a (segmentSource A) = b (segmentSource B) →
      (∀ j, j ≠ segmentSource B → ∀ i, a i ≠ b j) →
      ∀ (qa : stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q)
        (qb : stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q),
      ∃ (code : Pr P T Q prime U) (rate : ℕ), ∀ w W [NeZero (prime^w)], 0 < W →
      let V := (prime^w)^16*W
      let slot := a (segmentSource A)
      let work := fun stages (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin T)
        (S : Stacks T prime) => ∀ i, i ≠ segmentSource stages → ∀ h,
          (phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).tape i h =
            readAt blank (S.L (ports i)) (S.R (ports i))
              (h-(phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).head i)
      let lane := phaseIntervalChild 0 7 w W
      let size := phaseIntervalChild_volume (by decide : 0 ≤ 7) (by decide : 7 ≤ 8) w W
      ∀ (x : Fin V → ZMod 2) u S price, RecordPayload slot (fun _ => blank) 0 x S → work A a S → work B b S →
      (∀ loaded v D, RecordPayload slot (fun _ => blank) 0 loaded D →
        (∀ k, (∀ i, a i ≠ k) → D.L k = S.L k ∧ D.R k = S.R k) →
        ∃ z F n, Exec body middle (mk v D) n (mk z F) ∧ z.user = v.user ∧
          CleanupBound D F n (price+3*cleanupWeight (D.L slot) (D.R slot)) ∧
          RecordPayload slot (fun _ => blank) 0 (fun h : Fin V =>
            Shared50RecursiveNodeRows.transpose (v := lane) (one_dvd _) (fun k => loaded (k.cast size)) (h.cast size.symm)) F ∧
          ∀ i, i ≠ segmentSource B → F.L (b i) = D.L (b i) ∧ F.R (b i) = D.R (b i)) →
      ∃ z F n, ∃ y : Fin V → ZMod 2, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L slot) (S.R slot)+rate*V+390) ∧
        RecordPayload slot (fun _ => blank) 0 y F ∧
        ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord w (life.sourceFrame,0)) s,h)) =
          x (copyAddress.symm (s,h)) := by
  obtain ⟨C,rev,fwd,basis⟩ := selectedCopyOwnerBasis life scheduled
  let A := description _ rev.good
  let B := description _ fwd.good
  refine ⟨A,B,?_⟩
  intro a b shared apart qa qb
  let coeff := fun (stages : List (FlatCoordinateSchedule.Op 16)) => 13*(FlatCoordinateCleanSchedule.constant stages*(FlatCoordinateCleanSchedule.tapeCount stages+5))
  let enter := embProg a (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program A) qa))
  let leave := embProg b (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program B) qb))
  refine ⟨enter.seq (middle.seq leave),4*coeff A+coeff B,?_⟩
  intro w W inst pos V slot work lane size x u S price word initial final worker
  obtain ⟨loaded,y,first,last,action⟩ := basis w W pos x size
  obtain ⟨v,D,t,exec,user,cost,data,_,frame⟩ :=
    phaseBasisPayloadPass A a body qa x loaded first u S word initial
  obtain ⟨q,E,m,run,same,paid,moved,kept⟩ := worker loaded v D data frame
  rw [show slot = b (segmentSource B) from shared] at moved
  obtain ⟨z,F,n,back,zu,bill,out,_,_⟩ := phaseBasisPayloadPass B b body qb _ y last q E moved (by
    intro i h k
    obtain ⟨l,r⟩ := kept i h
    obtain ⟨ll,rr⟩ := frame _ (apart i h)
    rw [l,r,ll,rr]
    exact final i h k)
  refine ⟨z,F,_,y,exec.seq (run.seq back),zu.trans (same.trans user),?_,by simpa only [slot,shared] using out,action⟩
  intro js nd
  have stock := cost [slot] (by simp)
  change t+(cleanupWeight (D.L slot) (D.R slot)+0) ≤ (cleanupWeight (S.L slot) (S.R slot)+0)+(coeff A*V+78) at stock
  apply ((cost.seq (paid.seq bill)) js nd).trans
  apply Nat.add_le_add_left
  change coeff A*V+78+(price+3*cleanupWeight (D.L slot) (D.R slot)+(coeff B*V+78)) ≤ _
  rw [Nat.add_mul (4*coeff A) (coeff B),Nat.mul_assoc 4]
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
