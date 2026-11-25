module

public import IntegerMultBounds.MathlibTM2.M6.BitWideCapacity

public import IntegerMultBounds.MathlibTM2.M6.BitWideStageJoin

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance pairStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Execute two installed stages successively on one live parent. -/
theorem preparedWidePair {U K : Type} {T : ℕ} (blocks : ℕ) (a b : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (first : WideStageOn blocks a registers directory counters split temp buffer D R dst host)
    (second : WideStageOn blocks b registers directory counters split temp buffer D R dst host) :
    wideNodeStates ≤ Q →
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ (H : ℕ) (live : Fin (142081+2) ↪ Fin H) (control : Fin (T+N) ↪ Fin H)
      (source : Fin 9 ↪ Fin H) (oldChart flat : Fin 6 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧ (∀ i j, source i ≠ flat j) ∧
      (∀ i j, live i ≠ control j) ∧ (∀ i j, live i ≠ flat j) ∧ (∀ i j, control i ≠ flat j) ∧
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun stage phase j => stagePhaseChild stage phase (invocationPart j)
      p.cutoff < p.w+1 →
      (∀ stage ∈ [a,b], ∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child stage phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child stage phase j i)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let price := fun stage =>
        ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan live x S →
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        MoveControls p r fields cut count (caller temp) (caller buffer) (embStk control S) →
        (∀ i, S.R (source i) = sweepSeedWords p i.succ) →
        (∀ l, (∀ i, live i ≠ l) → (∀ i, control i ≠ l) → (∀ i, source i ≠ l) →
          S.L l = [] ∧ S.R l = []) →
        ∃ z G t y, Exec machine program (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (cost p+16*(S.R (control cut)).length+price a+price b) ∧ HelperFan live y G ∧
          (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (G.L j) (G.R j) ≤ 2*V+4) ∧
          (∀ j, G.L (control j) = S.L (control j) ∧ G.R (control j) = S.R (control j)) ∧
          (∀ j, G.L (source j) = S.L (source j) ∧ G.R (source j) = S.R (source j)) ∧
          (∀ l, (∀ i, live i ≠ l) → (∀ i, control i ≠ l) → (∀ i, source i ≠ l) → (∀ i, oldChart i ≠ l) → (∀ i, flat i ≠ l) →
            G.L l = S.L l ∧ G.R l = S.R l) ∧
          (∀ i : Fin 4, G.R (flat (i.castAdd 2)) = stageChartWords (p.w+1) (p.idleWidth*142080) false i) ∧
          (∀ i : Fin 2, G.R (flat (i.natAdd 4)) = []) ∧
          ∀ j : Fin (p.idleWidth*142080),
            let addr := fun v =>
              flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)
            readRoles addr y = (Piece.stage b).run ((Piece.stage a).run (readRoles addr x)) := by
  have left := preparedWideStage blocks a registers directory counters split temp buffer D R dst host first
  have right := preparedWideStage blocks b registers directory counters split temp buffer D R dst host second
  intro cap caller regs fields count bank r cut
  obtain ⟨m,x,p,s,ca,A,leftBody,lprog,lc,lb,xs,ps,sc,xp,xc,pc,runA⟩ := left ((stageStates_le a).trans cap)
  obtain ⟨n,y,q,t,cb,B,rightBody,rprog,rc,rb,yt,qt,tc,yq,yc,qc,runB⟩ := right ((stageStates_le b).trans cap)
  obtain ⟨place,owners,parents,sources,privateTape⟩ := wideStageJoin x p s y q t xp xs ps yq yt qt
  let front := Fin.castAddEmb n (n := m)
  let live := x.trans front
  let control := p.trans front
  let source := s.trans front
  let flat := cb.trans place
  let machine := Sum.elim (fun f => embProg front Sum.inl (leftBody f)) (fun f => embProg place Sum.inr (rightBody f))
  have own : y.trans place = live := Function.Embedding.ext (fun i => owners i)
  have par : q.trans place = control := Function.Embedding.ext (fun i => parents i)
  have src : t.trans place = source := Function.Embedding.ext (fun i => sources i)
  have flatOff j : place (cb j) = (cb j).natAdd m := privateTape _ (fun i => yc i j) (fun i => qc i j) (fun i => tc i j)
  have disj (i : Fin m) (j : Fin n) : front i ≠ j.natAdd m := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = m+j.val at h
    omega
  have fc i j : front i ≠ flat j := (flatOff j).symm ▸ disj i (cb j)
  refine ⟨m+n,live,control,source,ca.trans front,flat,A ⊕ B,machine,(embProg front Sum.inl lprog).seq (embProg place Sum.inr rprog),
    fun c => lc c+rc c,?_,fun i j => front.injective.ne (xs i j),fun i j => front.injective.ne (ps i j),
    fun i j => fc _ _,fun i j => front.injective.ne (xp i j),fun i j => fc _ _,fun i j => fc _ _,?_⟩
  · obtain ⟨C,h⟩ := lb
    obtain ⟨D,g⟩ := rb
    exact ⟨C+D,fun c => by simpa only [Nat.cast_add,add_mul] using add_le_add (h c) (g c)⟩
  intro localRate leafRate localRoom leafRoom c pos rows align off child wide rec V time price data u S rep weight controls words empty
  obtain ⟨v,E,i,middle,start,same,paid,inFan,stock,holdP,holdS,frameA,_,_,actA⟩ :=
    runA localRate leafRate localRoom leafRoom c pos rows align off wide (rec a (by simp)) data (embDn front u) (embStk front S) rep weight controls words
      (fun l ho hp hs => empty _ (fun i => front.injective.ne (ho i)) (fun i => front.injective.ne (hp i))
        (fun i => front.injective.ne (hs i)))
  obtain ⟨v',D,placedA,_,userA,viewA,awayA⟩ := exec_emb (body' := machine) (ι := Sum.inl) front.injective
    (fun _ => rfl) start u rfl S rfl
  rw [← viewA] at inFan stock holdP holdS frameA paid
  have liveD : HelperFan (y.trans place) middle D := own ▸ inFan
  have pKeep j : D.L (place (q j)) = S.L (control j) ∧ D.R (place (q j)) = S.R (control j) := by
    rw [parents]
    exact holdP j
  have sKeep j : D.L (place (t j)) = S.L (source j) ∧ D.R (place (t j)) = S.R (source j) := by
    rw [sources]
    exact holdS j
  obtain ⟨z,F,j,result,finish,last,bill,out,compact,keepP,keepS,frameB,chart,temps,actB⟩ :=
    runB localRate leafRate localRoom leafRoom c pos rows align off wide (rec b (by simp)) middle (embDn place v') (embStk place D) liveD
      (fun k => by
        change cleanupWeight (D.L (place (y _))) (D.R (place (y _))) ≤ _
        rw [owners]
        exact stock k)
      (controls.restore (fun j _ => pKeep j))
      (fun j => (sKeep j).2.trans (words j))
      (fun l ho hp hs => by
        have atTape := privateTape l ho hp hs
        have old := awayA _ (fun i => disj i l)
        have blank := empty (l.natAdd m) (fun i => disj _ _) (fun i => disj _ _) (fun i => disj _ _)
        change D.L (place l) = [] ∧ D.R (place l) = []
        rw [atTape]
        exact ⟨old.1.trans blank.1,old.2.trans blank.2⟩)
  obtain ⟨z',G,placedB,_,userB,viewB,awayB⟩ := exec_emb (body' := machine) (ι := Sum.inr) place.injective
    (fun _ => rfl) finish v' rfl D rfl
  rw [← viewB] at bill out compact keepP keepS frameB chart temps
  have endpoint : HelperFan (y.trans place) result G := out
  refine ⟨z',G,i+j,result,placedA.seq placedB,userB.trans (last.trans (userA.trans same)),?_,own ▸ endpoint,?_,?_,?_,?_,chart,temps,?_⟩
  · have total := (CleanupBound.place front awayA paid).seq (CleanupBound.place place awayB bill)
    intro js nd
    apply (total js nd).trans
    apply Nat.add_le_add_left
    change lc c+8*(S.R (control cut)).length+price a+(rc c+8*(D.R (place (q cut))).length+price b) ≤ _
    rw [(pKeep cut).2]
    dsimp only
    omega
  · intro k
    change cleanupWeight (G.L (front (x _))) (G.R (front (x _))) ≤ _
    rw [show front (x (k.castAdd 2)) = place (y (k.castAdd 2)) from (owners _).symm]
    exact compact k
  · intro k
    have h := keepP k
    change G.L (front (p k)) = _ ∧ G.R (front (p k)) = _
    rw [show front (p k) = place (q k) from (parents k).symm]
    exact ⟨h.1.trans (pKeep k).1,h.2.trans (pKeep k).2⟩
  · intro k
    have h := keepS k
    change G.L (front (s k)) = _ ∧ G.R (front (s k)) = _
    rw [show front (s k) = place (t k) from (sources k).symm]
    exact ⟨h.1.trans (sKeep k).1,h.2.trans (sKeep k).2⟩
  · intro l lo lp ls old flatOff
    have firstOff : D.L l = S.L l ∧ D.R l = S.R l := by
      by_cases hit : ∃ k, front k = l
      · obtain ⟨k,rfl⟩ := hit
        exact frameA k (fun i eq => lo i (congrArg front eq)) (fun i eq => lp i (congrArg front eq))
          (fun i eq => ls i (congrArg front eq)) (fun i eq => old i (congrArg front eq))
      · exact awayA l (fun i eq => hit ⟨i,eq⟩)
    have secondOff : G.L l = D.L l ∧ G.R l = D.R l := by
      by_cases hit : ∃ k, place k = l
      · obtain ⟨k,rfl⟩ := hit
        exact frameB k (fun i eq => lo i ((owners i).symm.trans (congrArg place eq)))
          (fun i eq => lp i ((parents i).symm.trans (congrArg place eq)))
          (fun i eq => ls i ((sources i).symm.trans (congrArg place eq))) (fun i eq => flatOff i (congrArg place eq))
      · exact awayB l (fun i eq => hit ⟨i,eq⟩)
    exact ⟨secondOff.1.trans firstOff.1,secondOff.2.trans firstOff.2⟩
  · exact fun k => (actB k).trans (congrArg (Piece.stage b).run (actA k))

end IntegerMultBounds.MathlibTM2.M6.BitNode
