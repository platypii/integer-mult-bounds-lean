module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseMovePlacement

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Both certified basis programs and an interval worker share one owner
payload. Charge the extra stock at child entry to the first basis pass. -/
theorem basisInterval (edge : ℕ × ℕ) (lo hi : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ 8)
    (profile : IntervalBasisAction edge lo hi) :
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)) (rate : ℕ), ∀ {P U : Type} {T Q : ℕ}
      (middle : Pr P T Q prime U)
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T),
      a (segmentSource A) = b (segmentSource B) →
      (∀ j, j ≠ segmentSource B → ∀ i, a i ≠ b j) →
      ∀ (qa : stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q)
        (qb : stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q),
      ∃ (code : Pr P T Q prime U), ∀ (body : P → Pr P T Q prime U) w W [NeZero (prime^w)], 0 < W →
      let V := (prime^w)^16*W
      let slot := a (segmentSource A)
      let work := fun stages (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin T)
        (S : Stacks T prime) => ∀ i, i ≠ segmentSource stages → ∀ h,
          (phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).tape i h =
            readAt blank (S.L (ports i)) (S.R (ports i))
              (h-(phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).head i)
      let lane := phaseIntervalChild lo hi w W
      let size := phaseIntervalChild_volume ordered fits w W
      ∀ (x : Fin V → ZMod 2) u S price (keep : Fin T → Prop),
      (∀ k, keep k → (∀ i, a i ≠ k) ∧ (∀ i, b i ≠ k)) → RecordPayload slot (fun _ => blank) 0 x S → work A a S → work B b S →
      (∀ loaded v D, RecordPayload slot (fun _ => blank) 0 loaded D →
        (∀ k, (∀ i, a i ≠ k) → D.L k = S.L k ∧ D.R k = S.R k) →
        (∀ js, js.Nodup → tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+rate*V+78) →
        ∃ z F n, Exec body middle (mk v D) n (mk z F) ∧ z.user = v.user ∧
          CleanupBound D F n (price+3*cleanupWeight (D.L slot) (D.R slot)) ∧
          RecordPayload slot (fun _ => blank) 0 (fun h : Fin V =>
            Shared50RecursiveNodeRows.transpose (v := lane) (one_dvd _) (fun k => loaded (k.cast size)) (h.cast size.symm)) F ∧
          (∀ i, i ≠ segmentSource B → F.L (b i) = D.L (b i) ∧ F.R (b i) = D.R (b i)) ∧
          ∀ k, keep k → F.L k = D.L k ∧ F.R k = D.R k) →
      ∃ z F n, ∃ y : Fin V → ZMod 2, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L slot) (S.R slot)+rate*V+390) ∧
        RecordPayload slot (fun _ => blank) 0 y F ∧
        (∀ k, keep k → F.L k = S.L k ∧ F.R k = S.R k) ∧
        ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord w edge) s,h)) =
          x (copyAddress.symm (s,h)) := by
  obtain ⟨C,rev,fwd,basis⟩ := profile
  let A := description _ rev.good
  let B := description _ fwd.good
  let coeff := fun (stages : List (FlatCoordinateSchedule.Op 16)) => 13*(FlatCoordinateCleanSchedule.constant stages*(FlatCoordinateCleanSchedule.tapeCount stages+5))
  refine ⟨A,B,4*coeff A+coeff B,?_⟩
  intro P U T Q middle a b shared apart qa qb
  let enter : Pr P T Q prime U := embProg a (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program A) qa))
  let leave := embProg b (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program B) qb))
  refine ⟨enter.seq (middle.seq leave),?_⟩
  intro body w W inst pos V slot work lane size x u S price keep outside word initial final worker
  obtain ⟨loaded,y,first,last,action⟩ := basis w W pos x size
  obtain ⟨v,D,t,exec,user,cost,data,_,frame⟩ :=
    phaseBasisPayloadPass A a body qa x loaded first u S word initial
  obtain ⟨q,E,m,run,same,paid,moved,kept,rest⟩ := worker loaded v D data frame (by
    intro js nd
    have paid := cost js nd
    change t+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+(coeff A*V+78) at paid
    rw [Nat.add_mul,Nat.mul_assoc 4]
    omega)
  rw [show slot = b (segmentSource B) from shared] at moved
  obtain ⟨z,F,n,back,zu,bill,out,_,after⟩ := phaseBasisPayloadPass B b body qb _ y last q E moved (by
    intro i h k
    obtain ⟨l,r⟩ := kept i h
    obtain ⟨ll,rr⟩ := frame _ (apart i h)
    rw [l,r,ll,rr]
    exact final i h k)
  refine ⟨z,F,_,y,exec.seq (run.seq back),zu.trans (same.trans user),?_,by simpa only [slot,shared] using out,?_,action⟩
  swap
  · intro k hk
    obtain ⟨l,r⟩ := after k (outside k hk).2
    obtain ⟨ll,rr⟩ := rest k hk
    obtain ⟨a,b⟩ := frame k (outside k hk).1
    exact ⟨l.trans (ll.trans a),r.trans (rr.trans b)⟩
  intro js nd
  have stock := cost [slot] (by simp)
  change t+(cleanupWeight (D.L slot) (D.R slot)+0) ≤ (cleanupWeight (S.L slot) (S.R slot)+0)+(coeff A*V+78) at stock
  apply ((cost.seq (paid.seq bill)) js nd).trans
  apply Nat.add_le_add_left
  change coeff A*V+78+(price+3*cleanupWeight (D.L slot) (D.R slot)+(coeff B*V+78)) ≤ _
  rw [Nat.add_mul (4*coeff A) (coeff B),Nat.mul_assoc 4]
  omega

/-- The private header tapes of one COPY basis pass. -/
def CopyBasisWorkspace {H : ℕ} (w W : ℕ) [NeZero (prime^w)]
    (ops : List (FlatCoordinateSchedule.Op 16)) (ports : Fin (FlatCoordinateCleanSchedule.tapeCount ops) ↪ Fin H)
    (S : Stacks H prime) : Prop :=
  let tapes := phaseBasisTapes ops (fun _ => 0 : Fin ((prime^w)^16*W) → ZMod 2)
  ∀ i, i ≠ segmentSource ops → ∀ h, tapes.tape i h =
    readAt blank (S.L (ports i)) (S.R (ports i)) (h-tapes.head i)

/-- Both basis banks can be seeded around any given interval worker image. -/
def CopyBasisSeedLayout {T H k : ℕ} (place : Fin T ↪ Fin H) (fan : Fin k ↪ Fin H) (A B : List (FlatCoordinateSchedule.Op 16))
    (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H) : Prop :=
  ∃ (ra : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
    (rb : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H),
    (∀ i j, place i ≠ ra j) ∧ (∀ i j, place i ≠ rb j) ∧ (∀ i j, ra i ≠ rb j) ∧
    (∀ i j, fan i ≠ ra j) ∧ (∀ i j, fan i ≠ rb j) ∧
  ∀ w W [NeZero (prime^w)] (worker : Stacks T prime), ∃ S : Stacks (H+2) prime,
    let D := embStk (Fin.castAddEmb 2) S
    embStk place D = worker ∧ CopyBasisWorkspace w W A a D ∧ CopyBasisWorkspace w W B b D ∧
    (∀ j : Fin 2, S.L (j.natAdd H) = [] ∧ S.R (j.natAdd H) = []) ∧
    let X := recordBasisStacks place ra rb worker (basisHeaderStacks A w W) (basisHeaderStacks B w W)
    D.L = X.L ∧ D.R = X.R

/-- Allocate the two basis banks and the interval worker around the selected
owner. The worker runs on its original tape count and procedure table.
Every other owner and both fan control tapes survive the conversion. -/
theorem placedBasisInterval (edge : ℕ × ℕ) (lo hi : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ 8)
    (profile : IntervalBasisAction edge lo hi) :
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)), ∀ {T : ℕ} (src : Fin T) (owner : Fin 142081),
    ∃ (H : ℕ) (place : Fin T ↪ Fin H)
      (fan : Fin (142081+2) ↪ Fin H) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H),
      place src = fan (owner.castAdd 2) ∧
      (∀ k, k ≠ src → ∀ j, fan j ≠ place k) ∧
      (∀ k, k ≠ segmentSource A → ∀ j, fan j ≠ a k) ∧
      (∀ k, k ≠ segmentSource B → ∀ j, fan j ≠ b k) ∧
      CopyBasisSeedLayout place fan A B a b ∧
      ∀ {P U : Type} {Q : ℕ} (body : P → Pr P T Q prime U) (interval : Pr P T Q prime U),
      stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
      stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q →
      let host := fun j => embProg place id (body j)
      ∃ (code : Pr P H Q prime U) (rate : ℕ), ∀ w W [NeZero (prime^w)], 0 < W →
      let V := (prime^w)^16*W
      let lane := phaseIntervalChild lo hi w W
      let size := phaseIntervalChild_volume ordered fits w W
      let work := fun stages (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin H)
        (S : Stacks H prime) => ∀ i, i ≠ segmentSource stages → ∀ h,
          (phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).tape i h =
            readAt blank (S.L (ports i)) (S.R (ports i))
              (h-(phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).head i)
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S price,
      HelperFan fan x S → work A a S → work B b S →
      (∀ loaded v D, RecordPayload src (fun _ => blank) 0 loaded D →
        (∀ k, k ≠ src → D.L k = S.L (place k) ∧ D.R k = S.R (place k)) →
        ∃ z F n, Exec body interval (mk v D) n (mk z F) ∧ z.user = v.user ∧
          CleanupBound D F n (price+3*cleanupWeight (D.L src) (D.R src)) ∧
          RecordPayload src (fun _ => blank) 0 (fun h : Fin V =>
            Shared50RecursiveNodeRows.transpose (v := lane) (one_dvd _) (fun k => loaded (k.cast size)) (h.cast size.symm)) F) →
      ∃ z F n, ∃ y : Fin V → ZMod 2, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L (place src)) (S.R (place src))+rate*V+390) ∧
        HelperFan fan (Function.update x owner y) F ∧
        ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord w edge) s,h)) =
          x owner (copyAddress.symm (s,h)) := by
  obtain ⟨A,B,rate,build⟩ := basisInterval edge lo hi ordered fits profile
  refine ⟨A,B,?_⟩
  intro T src owner
  obtain ⟨H,place,fan,a,b,srcAt,enterAt,leaveAt,other,pre,post,ra,rb,pa,pb,ab,fa,fb,sameA,sameB⟩ := phaseMoveBanks src owner A B
  have privatePort {m : ℕ} (ports : Fin m ↪ Fin H) (slot : Fin m)
      (shared : ports slot = fan (owner.castAdd 2))
      (apart : ∀ j, j ≠ owner.castAdd 2 → ∀ k, ports k ≠ fan j) :
      ∀ k, k ≠ slot → ∀ j, fan j ≠ ports k := by
    intro k ne j
    by_cases eq : j = owner.castAdd 2
    · rw [eq,← shared]
      exact ports.injective.ne ne.symm
    · exact (apart j eq k).symm
  refine ⟨H,place,fan,a,b,srcAt,privatePort place src srcAt (fun j ne => (other j ne).1),
    privatePort a _ enterAt (fun j ne => (other j ne).2.1),
    privatePort b _ leaveAt (fun j ne => (other j ne).2.2),?_,?_⟩
  · refine ⟨ra,rb,pa,pb,ab,(fun i j => fa j i),(fun i j => fb j i),?_⟩
    intro w W inst worker
    let X := recordBasisStacks place ra rb worker (basisHeaderStacks A w W) (basisHeaderStacks B w W)
    let S : Stacks (H+2) prime := ⟨worker.inp,worker.out,Fin.addCases X.L (fun _ => []),Fin.addCases X.R (fun _ => [])⟩
    obtain ⟨rec,left,right⟩ := recordBasisStacks_banks place ra rb pa pb ab worker
      (basisHeaderStacks A w W) (basisHeaderStacks B w W)
    have basis (ops : List (FlatCoordinateSchedule.Op 16)) (ports priv : Fin (FlatCoordinateCleanSchedule.tapeCount ops) ↪ Fin H)
        (eq : ∀ i, i ≠ segmentSource ops → ports i = priv i)
        (stored : ∀ i, X.L (priv i) = (basisHeaderStacks ops w W).L i ∧ X.R (priv i) = (basisHeaderStacks ops w W).R i) :
        CopyBasisWorkspace w W ops ports (embStk (Fin.castAddEmb 2) S) := by
      intro i ne h
      simp only [embStk,S,Function.comp_apply,Fin.castAddEmb_apply,Fin.addCases_left,eq i ne,(stored i).1,(stored i).2]
      simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
        basisHeaderStacks_rep (w := w) (W := W) ops (fun _ => 0) i h
    refine ⟨S,?_,basis A a ra sameA left,basis B b rb sameB right,(fun j => by simp [S]),?_,?_⟩
    rotate_left
    · funext i; simp [embStk,S,X]
    · funext i; simp [embStk,S,X]
    apply Stacks.ext
    · rfl
    · rfl
    · funext i
      simpa only [S,embStk,Function.comp_apply,Fin.castAddEmb_apply,Fin.addCases_left] using (rec i).1
    · funext i
      simpa only [S,embStk,Function.comp_apply,Fin.castAddEmb_apply,Fin.addCases_left] using (rec i).2
  intro P U Q body interval qa qb host
  obtain ⟨code,run⟩ := build (embProg place id interval) a b (enterAt.trans leaveAt.symm)
    (fun i ne => (post i ne).1) qa qb
  refine ⟨code,rate,?_⟩
  intro w W inst pos V lane size work x u S price live initial final child
  let keep := fun k => ∃ i, i ≠ owner.castAdd 2 ∧ fan i = k
  have payload : RecordPayload (a (segmentSource A)) (fun _ => blank) 0 (x owner) S := by
    rw [enterAt]
    exact fun h => fanPayload live owner h
  have shared := enterAt.trans srcAt.symm
  obtain ⟨z,F,n,y,exec,user,cost,out,kept,action⟩ := run host w W pos (x owner) u S price keep
    (by rintro _ ⟨i,ne,rfl⟩; exact (other i ne).2) payload initial final (by
      intro loaded v D word same _
      rw [shared] at word
      obtain ⟨q,E,m,runI,qu,bill,returned⟩ := child loaded (embDn place v) (embStk place D) word
        (fun k ne => same _ (pre k ne))
      obtain ⟨last,G,placed,_,zu,view,frame⟩ := exec_emb (body' := host) (ι := id) place.injective
        (fun _ => rfl) runI v rfl D rfl
      subst E
      refine ⟨last,G,m,placed,zu.trans qu,?_,?_,fun i ne => frame _ (post i ne).2,?_⟩
      · rw [shared]
        exact CleanupBound.place place frame bill
      · rw [shared]
        exact returned
      · rintro _ ⟨i,ne,rfl⟩
        exact frame _ (other i ne).1)
  rw [shared] at cost
  rw [enterAt] at out
  exact ⟨z,F,n,y,exec,user,cost,fanUpdate owner y live out (fun i ne => kept _ ⟨i,ne,rfl⟩),action⟩

/-- Surround an installed MOVE conversion with the scalar gates at its literal
phase position. The input owner stock is charged once, before the prefix. -/
theorem scalarAroundBasisInterval (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    let owners : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage phase.1 phase.2,ownerTape_injective ..⟩
    let i := selectedPhaseIndex afterCopy j
    let owner := owners (paidRegister i.val)
    let edge := selectedMoveEdge afterCopy j
    ∃ states, ∀ {T Q : ℕ} {P U : Type}, states ≤ Q → ∀ (fan : Fin (142081+2) ↪ Fin T)
      (body : P → Pr P T Q prime U) (middle : Pr P T Q prime U),
    ∃ (code : Pr P T Q prime U) (rate : ℕ), ∀ w W [NeZero (prime^w)],
      let V := (prime^w)^16*W
      let slot := fan (owner.castAdd 2)
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S price, 0 < V → HelperFan fan x S →
      let start := (selectedPhaseSchedule afterCopy).1[j.val].1.foldl (scalarOwnerEffect owners) x
      (∀ v D, HelperFan fan start D → (∀ k, (∀ i, fan i ≠ k) → D.L k = S.L k ∧ D.R k = S.R k) →
        ∃ q E m y, Exec body middle (mk v D) m (mk q E) ∧ q.user = v.user ∧
          CleanupBound D E m (price+3*cleanupWeight (D.L slot) (D.R slot)) ∧ HelperFan fan (Function.update start owner y) E ∧
          ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord w edge) s,h)) =
            start owner (copyAddress.symm (s,h))) →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+3*cleanupWeight (S.L slot) (S.R slot)+rate*V) ∧
        HelperFan fan (selectedMoveOutput (w := w) (W := W) stage phase afterCopy j x) F := by
  intro owners i owner edge
  obtain ⟨states,gates⟩ := scalarOwnerLinear owners
  refine ⟨states,?_⟩
  intro T Q P U room fan body middle
  obtain ⟨allowed,tailAllowed⟩ := selectedPhaseGates afterCopy j
  obtain ⟨g,gr,firstGates⟩ := gates (U := U) room _ allowed
  obtain ⟨h,hr,suffix⟩ := gates (U := U) room _ tailAllowed
  refine ⟨(embProg fan Empty.elim g).seq (middle.seq (embProg fan Empty.elim h)),4*gr+hr,?_⟩
  intro w W inst V slot x u S price pos live start convert
  have lift {code : Pr Empty (142081+2) Q prime U} {x y : Fin 142081 → Fin V → ZMod 2} {fee : ℕ}
      (run : ∀ v D, HelperFan (Function.Embedding.refl _) x D →
        ∃ z F n, Exec Empty.elim code (mk v D) n (mk z F) ∧ CleanupBound D F n fee ∧
          z.user = v.user ∧ HelperFan (Function.Embedding.refl _) y F)
      (v : HS T Q prime U) (D : Stacks T prime) (ready : HelperFan fan x D) :
      ∃ last G n, Exec body (embProg fan Empty.elim code) (mk v D) n (mk last G) ∧ last.user = v.user ∧
        CleanupBound D G n fee ∧ HelperFan fan y G ∧
        ∀ k, (∀ i, fan i ≠ k) → G.L k = D.L k ∧ G.R k = D.R k := by
    obtain ⟨z,F,n,exec,paid,user,out⟩ := run (embDn fan v) (embStk fan D) ready
    obtain ⟨last,G,placed,_,same,view,frame⟩ := exec_emb (body' := body) (ι := Empty.elim) fan.injective
      (fun f => nomatch f) exec v rfl D rfl
    rw [← view] at paid out
    exact Exists.intro last ⟨G,n,placed,same.trans user,CleanupBound.place fan frame paid,
      (show HelperFan fan y G from out),frame⟩
  obtain ⟨v,D,t,enter,user,first,started,frame⟩ := lift (firstGates pos x) u S live
  obtain ⟨q,E,m,y,exec,same,paid,out,read⟩ := convert v D started frame
  have mem := List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove) i.isLt)
  have effect := moveOwnerEffect_of_exec owners start i.val edge (Geometry.Moves.phase_checked edge mem.1) y read
  rw [effect] at out
  obtain ⟨z,F,n,leave,zu,last,result,_⟩ := lift (suffix pos _) q E out
  refine ⟨z,F,_,enter.seq (exec.seq leave),zu.trans (same.trans user),?_,?_⟩
  · intro js nd
    apply ((first.seq (paid.seq last)) js nd).trans
    apply Nat.add_le_add_left
    have growth := first [slot] (by simp)
    change t+(cleanupWeight (D.L slot) (D.R slot)+0) ≤ (cleanupWeight (S.L slot) (S.R slot)+0)+gr*V at growth
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · have facts := selectedPhaseIndex_spec afterCopy j
    dsimp only [selectedMoveOutput]
    rw [← facts.1,← facts.2]
    exact result

end IntegerMultBounds.MathlibTM2.M6.BitNode
