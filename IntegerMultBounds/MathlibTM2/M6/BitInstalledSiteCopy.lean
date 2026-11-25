module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteScalar

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Charge both cleanup passes against the entry stacks. The recursive part of
the window's price occurs only in the original execution bound. -/
private theorem releaseCopyWindow {P U : Type} {T Q V : ℕ} (host : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T)
    (work : List (Fin T)) (nd : work.Nodup) (off : ∀ i, fan i ∉ work)
    (regs : ∀ i : Fin 142081, [fan (i.castAdd 2),aux 0,aux 1].Nodup)
    (u v : HS T Q prime U) (S D : Stacks T prime) n price stock
    (x : Fin 142081 → Fin V → ZMod 2) (exec : Exec host code (mk u S) n (mk v D))
    (paid : CleanupBound S D n price) (live : HelperFan fan x D)
    (bounded : ∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ stock)
    (tmp : D.L (aux 0) = []) (buf : D.R (aux 0) = []) (saved : D.R (aux 1) = [])
    (frame : ∀ k, k ∉ Set.range fan → k ∉ work → D.L k = S.L k ∧ D.R k = S.R k) :
    let owners := List.finRange 142081
    let pack := owners.foldr (fun i tail => (compactOwner (fan (i.castAdd 2)) (aux 0) (aux 1)).seq tail) (.act .done)
    ∃ z F t, Exec host ((code.seq pack).seq (clearWorkTapes work)) (mk u S) t (mk z F) ∧ z.user = v.user ∧
      CleanupBound S F t (price+142081*(stock+14*V+19)+1+tapeCharge cleanupWeight work S+1) ∧
      HelperFan fan x F ∧ (∀ i : Fin 142081, F.L (fan (i.castAdd 2)) = [] ∧
        F.R (fan (i.castAdd 2)) = List.ofFn (fun h => SparseRoleCircuit.encode (x i h))) ∧
      (∀ k ∈ work, F.L k = [] ∧ F.R k = []) ∧
      ∀ k, k ∉ Set.range fan → k ∉ work → F.L k = S.L k ∧ F.R k = S.R k := by
  intro owners pack
  obtain ⟨q,G,m,run,user,cost,rep,words,held⟩ := compactReturnedOwners host fan (aux 0) (aux 1) regs
    owners (List.nodup_finRange _) x v S D n price stock paid live (fun i _ => bounded i) tmp buf saved
  obtain ⟨z,same,clear⟩ := clearWorkTapes_exec host work nd q G
  let F := {G with L := fun k => if k ∈ work then [] else G.L k,
                   R := fun k => if k ∈ work then [] else G.R k}
  have empty k (hk : k ∈ work) : F.L k = [] ∧ F.R k = [] := by simp [F,hk]
  refine ⟨z,F,_,(exec.seq run).seq clear,same.trans user,?_,?_,?_,empty,?_⟩
  · simpa only [owners,List.length_finRange,tapeCharge,cleanupWeight] using cleanupBound_clearBank work nd cost
      (Nat.le_refl (tapeCharge cleanupWeight work G+1)) empty
      (fun k => by by_cases h : k ∈ work <;> simp [F,h])
  · intro i h
    simpa only [embStk,Function.comp_apply,F,ite_eq_right (off i)] using rep i h
  · intro i
    simpa only [F,ite_eq_right (off _)] using words i (List.mem_finRange i)
  · intro k hf hw
    have eq := held k (fun i _ e => hf ⟨_,e⟩)
    simpa only [F,ite_eq_right hw] using And.intro (eq.1.trans (frame k hf hw).1) (eq.2.trans (frame k hf hw).2)

/-- Execute one COPY lifecycle on the recursive interval table, including the
load into the helper, its basis conversion, and the updates to all targets. -/
theorem installedSiteCopy (stage : Fin 9) (phase : StageRun) (j : CopyIndex) :
    let spec := basisOccurrence (.inl j)
    let ix : NodeIntervalSite := .inl (stage,phase,.inl j)
    let life := Copy.lifecycles[j.val]
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)) (basisRate states : ℕ),
    ∀ {P U : Type} {T Q : ℕ} (intervals : NodeIntervalSite → Pr P T Q prime U)
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T)
      (ports : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
      (base : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
      (out : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned fan : Fin (142081+2) ↪ Fin T)
      (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (entry : P),
    let work := scalarWindowWork a b (ports ix) (base ix) (out ix) fan
    (∀ k, k ∉ Set.range fixed → k ∉ Set.range returned → k ∈ slots) →
    SiteBasisLayout A B a b (ports ix) (base ix) (out ix) fan (spec.owner stage phase) →
    (∀ k, fixed k ∉ Set.range a ∧ fixed k ∉ Set.range fan) →
    (∀ k, returned k ∉ Set.range a ∧ returned k ∉ Set.range fan) →
    (∀ k, aux k ∉ Set.range a ∧ aux k ∉ Set.range fan) →
    (∀ k, k ≠ rowSource → base ix k ∉ Set.range fan) → (∀ k, out ix k ∉ Set.range fan) →
    (∀ k, aux k ∉ work) →
    states ≤ Q → stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
    stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q →
    ∃ code, ∀ host setup swaps, ScheduledIntervalsRun host intervals entry ports base fixed out returned aux slots setup swaps →
    ∀ rate, 600 ≤ rate →
    let loadRate := 13*(75*142088+6)
    let r := rate+loadRate+(basisRate+78)
    ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    ∀ record dest q (initial : Fin V → ZMod 2) (x : Fin 142081 → Fin V → ZMod 2) u S parent (seed : Stacks T prime),
    HelperFan fan x S →
    (∀ k : Fin 35, k ≠ 24 → S.L ((scheduledRecordPorts (ports ix)) k) = seed.L ((scheduledRecordPorts (ports ix)) k) ∧
      S.R ((scheduledRecordPorts (ports ix)) k) = seed.R ((scheduledRecordPorts (ports ix)) k)) →
    RecordReady (b := prime) (w := p.w) (W := W) (d := 16) (scheduledRecordPorts (ports ix))
      M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q initial seed →
    (∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports ix k) = [] ∧ S.R (ports ix k) = []) →
    SiteMoveReady (base ix) fixed (out ix) returned aux slots p rate S parent →
    CopyBasisWorkspace (p.w+1) W A a S → CopyBasisWorkspace (p.w+1) W B b S →
    S.L (aux 0) = [] → (∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ rate*p.cells) →
    ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (spec.child stage phase))+
        (setup ix r+swaps ix*swapVolumeRate p.w+basisRate+390+3*(rate+loadRate))*p.cells+
        13*(76*(life.targets.length+2)*V*142088+12)+142081*(rate*p.cells+14*V+19)+1+work.length*(rate*p.cells)+1) ∧ HelperFan fan y F ∧
      (∀ i : Fin 142081, F.L (fan (i.castAdd 2)) = [] ∧ F.R (fan (i.castAdd 2)) = List.ofFn (fun h => SparseRoleCircuit.encode (y i h))) ∧
      (∀ k ∈ work, F.L k = [] ∧ F.R k = []) ∧
      CopyFanoutEffect stage phase.1 phase.2 life (List.getElem_mem ..) (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x y ∧
      ∀ k, k ∉ Set.range fan → k ∉ work → F.L k = S.L k ∧ F.R k = S.R k := by
  intro spec ix life
  obtain ⟨A,B,basisRate,install⟩ := installedSiteBasis stage phase (.inl j)
  obtain ⟨l,h,load,finish,fanout⟩ := copyFanoutWithLoadBound stage phase.1 phase.2 life (List.getElem_mem ..)
  refine ⟨A,B,basisRate,max l h,?_⟩
  intro P U T Q intervals a b ports base fixed out returned fan aux slots entry work covers layout ff fr fa baseOff outOff auxOff room qa qb
  obtain ⟨convert,run⟩ := install (intervals ix) a b (ports ix) (base ix) fixed (out ix) returned aux slots entry fan layout
    (fun k => (ff k).1) (fun k => (fr k).1) (fun k => (fa k).1) qa qb
  obtain ⟨ql,qh⟩ := max_le_iff.mp room
  let core := (embProg fan Empty.elim (foreign (liftQ load ql))).seq
    (convert.seq (embProg fan Empty.elim (foreign (liftQ finish qh))))
  let pack : Pr P T Q prime U := (List.finRange 142081).foldr (fun i tail => (compactOwner (fan (i.castAdd 2)) (aux 0) (aux 1)).seq tail) (.act .done)
  refine ⟨(core.seq pack).seq (clearWorkTapes work),?_⟩
  intro host setup swaps table rate large loadRate r p blocks pos rows label wide D R smaller W M inst V
    record dest q initial x u S parent seed live regs stored clean ready pre post tmp bounded
  let tree := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (spec.child stage phase))
  let fee := tree+(setup ix r+swaps ix*swapVolumeRate p.w+basisRate+390+3*(rate+loadRate))*p.cells
  have cells : V = p.cells := p.stageCells
  have positive : 0 < V := by rw [cells]; have := p.remainderSetup_le 1; omega
  have digits := FlatCoordinateDimensions.bits_length_le_twice (Nat.le_refl V) positive
  obtain ⟨z,F,n,exec,bill,user,rep,frame⟩ := fanout fan [] (by simp) ql qh host convert fee true
    (fun k => k ∉ work) x (Nat.pos_of_mul_pos_left positive) u S live (by as_aux_lemma =>
      intro v E loaded off growth
      have outside k (hk : k ∉ Set.range fan) := off k (fun i eq => hk ⟨i,eq⟩)
      have bound k := growth [k] (by simp)
      have inc k : cleanupWeight (E.L k) (E.R k) ≤ cleanupWeight (S.L k) (S.R k)+loadRate*p.cells := by
        have est := bound k
        change 0+(cleanupWeight (E.L k) (E.R k)+0) ≤ cleanupWeight (S.L k) (S.R k)+0+
          13*((14*V+14*(FlatCoordinateSchedule.bits V).length+33)*142088+6) at est
        dsimp [loadRate]
        omega
      have site := ready.afterPass fan E loadRate inc outside baseOff (fun k => (ff k).2)
        (fun k => (fr k).2) outOff (fun k => (fa k).2)
      obtain ⟨forward,backward,keep,scratch⟩ := layout.windowEntry _ _ S E (fun k hk =>
        outside k (by simp only [scalarWindowWork,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq] at hk; exact hk.1)) pre post clean
      obtain ⟨z,G,m,y,exec,same,cost,answer,untouched,action⟩ := run host (rate+loadRate) (setup ix r) (swaps ix)
        (table ix r (by dsimp [r]; omega)) p blocks pos rows label wide D R smaller record dest q initial _ v E parent seed
        loaded (fun k ne => ⟨((keep k ne).1).trans (regs k ne).1,((keep k ne).2).trans (regs k ne).2⟩)
        stored scratch site forward backward
      refine ⟨z,G,m,y,exec,?_,same,by simpa only [basisOccurrence,HelperFan,Function.update_idem] using answer,
        by simpa only [basisOccurrence,Function.update_self] using action,?_⟩
      · change CleanupBound E G (m+0) (fee+0)
        intro js nd
        apply (cost js nd).trans
        apply Nat.add_le_add_left
        have stock := site.payload
        rw [← layout.source] at stock
        change tree+(setup ix r+swaps ix*swapVolumeRate p.w+basisRate+390)*p.cells+3*_ ≤ fee+0
        dsimp only [fee]
        rw [Nat.add_zero,Nat.add_mul (setup ix r+swaps ix*swapVolumeRate p.w+basisRate+390),Nat.mul_assoc 3]
        omega
      · intro k hk hf
        have miss : k ∉ Set.range fan := fun ⟨i,eq⟩ => hf i eq
        simp only [work,scalarWindowWork,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
          and_iff_right miss,not_or] at hk
        exact untouched k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2)
  have held k (hk : k ∉ Set.range fan) (hw : k ∉ work) := frame k hw (fun i eq => hk ⟨i,eq⟩)
  have scratch i := held (aux i) (fa i).2 (auxOff i)
  have distinct (i : Fin 142081) : [fan (i.castAdd 2),aux 0,aux 1].Nodup := by
    have ne (h : Fin 2) : fan (i.castAdd 2) ≠ aux h := fun eq => (fa h).2 ⟨_,eq⟩
    simp [List.nodup_cons,ne,aux.injective.ne (by decide : (0 : Fin 2) ≠ 1)]
  have safe i : fan i ∉ work := by simp [work,scalarWindowWork]
  obtain ⟨last,G,m,finish,same,paid,done,words,empty,rest⟩ := releaseCopyWindow host core fan aux work
    ((List.nodup_finRange _).filter _) safe distinct u z S F n (fee+13*(76*(life.targets.length+2)*V*142088+12))
    (rate*p.cells) _ exec (by simpa only [workerCost,nativePrice,ite_true,List.isEmpty_nil,tapeCharge,
      List.map_nil,List.sum_nil,Nat.add_zero] using bill) rep bounded ((scratch 0).1.trans tmp)
    ((scratch 0).2.trans ready.tmp) ((scratch 1).2.trans ready.saved) held
  refine ⟨last,G,m,_,finish,same.trans user,?_,done,words,empty,
    copyFanout_effect stage phase.1 phase.2 life (List.getElem_mem ..) (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x,rest⟩
  intro js nd
  apply (paid js nd).trans
  apply Nat.add_le_add_left
  have stock := ready.workStock large work (fun k _ _ => by
    by_cases f : k ∈ Set.range fixed
    · exact Or.inr (Or.inl f)
    by_cases r : k ∈ Set.range returned
    · exact Or.inr (Or.inr r)
    exact Or.inl (covers k f r))
  exact Nat.add_le_add_right (Nat.add_le_add_left stock _) 1

end IntegerMultBounds.MathlibTM2.M6.BitNode
