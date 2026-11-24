module

public import IntegerMultBounds.MathlibTM2.M6.BitBandInitializedStage
public import IntegerMultBounds.MathlibTM2.M6.BitCompactBandStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

noncomputable def bandStagePrice (n : Fin 9) (D R pack : ℝ) (setup : ℕ) (base swaps : StageRun → ℕ)
    (c : CutoffNodeInput) : ℕ :=
  let V := (prime^(c.w+1))^16*c.stageWidth
  let price := fun i : ℕ => if h : i < nodeChildren5.length then
    cutoffTreeBudget D R c.cutoff (c.depth-(c.path.length+1)) (scheduledChild prime c.node ⟨i,h⟩) else 0
  ⌈pack*((V : ℝ)*((c.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
    (setup*c.cells+(stageRuns.map (fun j => (base j+swaps j*swapVolumeRate c.w)*V)).sum)+
    ((List.range' (stageChildStart n) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map price).sum

private theorem bandStagePrice_add (n D R pack a b base swaps c) :
    bandStagePrice n D R pack (a+b) base swaps c =
      a*c.cells+bandStagePrice n D R pack b base swaps c := by
  simp only [bandStagePrice]
  rw [Nat.add_mul]
  omega

/-- Execute the stage directly from the ten sweep words and the live owner bank. -/
theorem preparedBandStage {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (H : ℕ) (fan : Fin (142081+2) ↪ Fin H),
    let bank := Fin.castAddEmb (353+6+9) (n := (H+37)+7)
    let core := ((Fin.castAddEmb 37 (n := H)).trans (Fin.castAddEmb 7)).trans bank
    let header := ((Fin.natAddEmb H (m := 37)).trans (Fin.castAddEmb 7)).trans bank
    let dims := (Fin.natAddEmb (H+37) (m := 7)).trans bank
    let extra := Fin.natAddEmb ((H+37)+7) (m := 353+6+9)
    let archive := ((Fin.castAddEmb 6 (n := 353)).trans (Fin.castAddEmb 9)).trans extra
    let outer := ((Fin.natAddEmb 353 (m := 6)).trans (Fin.castAddEmb 9)).trans extra
    let source := Fin.cons (α := fun _ : Fin 10 => Fin (((H+37)+7)+(353+6+9))) (dims 6)
      ((Fin.natAddEmb (353+6) (m := 9)).trans extra)
    ∃ (P : Type) (host : P → Pr P (((H+37)+7)+(353+6+9)) Q prime U)
      (code : Pr P (((H+37)+7)+(353+6+9)) Q prime U) (setup : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ),
      ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      ∀ (x : Fin 142081 → Fin ((prime^(c.w+1))^16*c.stageWidth) → ZMod 2) u S,
      HelperFan (fan.trans core) x S → (∀ i, (∀ j, fan j ≠ i) → S.L (core i) = [] ∧ S.R (core i) = []) →
      (∀ i, S.R (source i) = sweepSeedWords c i) →
      (∀ i, S.L (header i) = [] ∧ S.R (header i) = []) →
      (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
      (∀ i, S.R (outer i) = []) → (∀ i : Fin 6, S.R (dims (i.castAdd 1)) = []) →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧ HelperFan (fan.trans core) y F ∧
        RestoredBorrowedStage n (c.w+1) c.B c.stageFactor x y ∧
        ∀ js, js.Nodup →
          t+tapeCharge cleanupWeight (frameSlots (fan.trans core)) F+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+bandStagePrice n D R pack setup base swaps c+
            tapeCharge cleanupWeight (frameSlots (fan.trans core)) S := by
  obtain ⟨q,compile⟩ := initializedBandStage (U := U) n
  let headerStates := (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)
  refine ⟨max q headerStates,?_⟩
  intro Q fits
  obtain ⟨minimum,leaf,build⟩ := compile ((le_max_left ..).trans fits)
  refine ⟨minimum,leaf,?_⟩
  intro coefficient large
  obtain ⟨T,localFan,P,body,worker,setupRate,base,swaps,pack,run⟩ := build coefficient large
  generalize _h : LeafCore.small = L at body worker run
  let H := 80+((T+273)+L)
  let owner := ((Fin.castAddEmb 273 (n := T)).trans (Fin.castAddEmb L)).trans (Fin.natAddEmb 80)
  let fan := localFan.trans owner
  refine ⟨H,fan,?_⟩
  intro bank core header dims extra archive outer source
  let host := fun f => embProg bank id (body f)
  obtain ⟨setup,r,prepare⟩ := prepareCompactWorker H host ((le_max_right ..).trans fits)
  refine ⟨P,host,setup.seq (embProg bank id worker),2*r+setupRate,base,swaps,pack,?_⟩
  intro c blocks root rows label band R enough x u S live free words vacant clean clear blank
  obtain ⟨v,D,a,start,user,paid,heads,dim,_,keep⟩ := prepare c u S words vacant clean clear blank
  have ready : HelperFan (fan.trans core) x D := by
    intro i j
    change _ = readAt _ (D.L (core (fan i))) (D.R (core (fan i))) _
    rw [(keep _).1,(keep _).2]
    exact live i j
  have empty i (away : ∀ j, fan j ≠ i) :=
    And.intro ((keep i).1.trans (free i away).1) ((keep i).2.trans (free i away).2)
  obtain ⟨z,F,m,y,exec,same,done,act,bill⟩ := run c blocks root rows label band R enough x (embDn bank v) (embStk bank D) ready heads
    (fun j => empty _ (fun i => ((archiveSetupPlacement_frame j).1 (localFan i)).symm))
    (fun j => empty _ (fun i => by intro eq; have h := congrArg Fin.val eq; change 80+(localFan i).val = 80+(T+273+j.val) at h; omega))
    (fun j away => empty _ (fun i h => away i (owner.injective h)))
    (dim 0) (dim 1) (dim 2) (dim 3) (dim 4) (dim 5) (dim 6)
  let inside := (fan.trans (Fin.castAddEmb 37)).trans (Fin.castAddEmb 7)
  obtain ⟨w,G,placed,last,out,action,cost⟩ := runPreparedStage bank inside body worker setup u v S D a (r*c.cells)
    (RestoredBorrowedStage n (c.w+1) c.B c.stageFactor x) start user paid exec same done act
  refine ⟨w,G,a+m,y,placed,last,out,action,?_⟩
  have project (S : Stacks ((H+37)+7) prime) :
      tapeCharge cleanupWeight (frameSlots localFan)
        (embStk owner (embStk (Fin.castAddEmb 37) (embStk (Fin.castAddEmb 7) S))) =
        tapeCharge cleanupWeight (frameSlots inside) S := by
    simp [inside,fan,tapeCharge,frameSlots,List.map_reverse,embStk,Function.comp_def]
  have inner := cost (bandStagePrice n coefficient R pack setupRate base swaps c) (by
    intro js nd
    have h := bill js nd
    rw [project,project] at h
    simpa only [bandStagePrice,Nat.add_assoc] using h)
  intro js nd
  have ports : inside.trans bank = fan.trans core := by ext i; rfl
  have h := inner js nd
  rw [ports] at h
  rw [bandStagePrice_add,Nat.mul_assoc]
  exact h

/-- Install the stage input from the node’s packed words, preserving the directory bill. -/
theorem seededBandStage {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (T : ℕ) (fan : Fin (142081+2) ↪ Fin T) (Label : Type) (host : Label → Pr Label T Q prime U)
      (code : Pr Label T Q prime U) (setup : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ)
      (seed : CutoffNodeInput → Stacks T prime),
      LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells seed ∧
      ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      ∀ (x : Fin 142081 → Fin ((prime^(c.w+1))^16*c.stageWidth) → ZMod 2) u S, HelperFan fan x S →
      (∀ j, (∀ i, fan i ≠ j) → S.L j = (seed c).L j ∧ S.R j = (seed c).R j) →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧ HelperFan fan y F ∧
        RestoredBorrowedStage n (c.w+1) c.B c.stageFactor x y ∧
        ∀ js, js.Nodup →
          t+tapeCharge cleanupWeight (frameSlots fan) F+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+bandStagePrice n D R pack setup base swaps c+
            tapeCharge cleanupWeight (frameSlots fan) S := by
  classical
  obtain ⟨states,build⟩ := preparedBandStage (U := U) n
  refine ⟨states,?_⟩
  intro Q room
  obtain ⟨minimum,leaf,compile⟩ := build room
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨H,fan,Label,host,code,setup,base,swaps,pack,run⟩ := compile D large
  let T := ((H+37)+7)+(353+6+9)
  let core := ((Fin.castAddEmb 37 (n := H)).trans (Fin.castAddEmb 7)).trans (Fin.castAddEmb (353+6+9))
  let ports : Fin 10 ↪ Fin T := ⟨Fin.cons (α := fun _ : Fin 10 => Fin T)
    ⟨H+43,by dsimp [T]; omega⟩ (fun i : Fin 9 => ⟨H+403+i.val,by dsimp [T]; omega⟩),by
      intro i j eq
      induction i using Fin.cases <;> induction j using Fin.cases
      · rfl
      · rename_i j; have h := congrArg Fin.val eq; change H+43 = H+403+j.val at h; omega
      · rename_i i; have h := congrArg Fin.val eq; change H+403+i.val = H+43 at h; omega
      · rename_i i j; have h := congrArg Fin.val eq; change H+403+i.val = H+403+j.val at h
        exact congrArg Fin.succ (Fin.ext (by omega))⟩
  have off (j : Fin T) (lo : j.val < H+403) (cut : j.val ≠ H+43) : ∀ i, ports i ≠ j := by
    intro i eq
    have h := congrArg Fin.val eq
    induction i using Fin.cases with
    | zero => exact cut h.symm
    | succ i => change H+403+i.val = j.val at h; omega
  let seed (c : CutoffNodeInput) : Stacks T prime := ⟨[],[],fun _ => [],
    Function.extend ports (sweepSeedWords c) (fun _ => [])⟩
  have loader : LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells seed :=
    compactSweepRecordLoader ports ⟨H,by dsimp [T]; omega⟩ ⟨H+1,by dsimp [T]; omega⟩
      (fun eq => by have h := congrArg Fin.val eq; dsimp at h; omega)
      (off _ (by dsimp; omega) (by dsimp; omega)) (off _ (by dsimp; omega) (by dsimp; omega))
  refine ⟨T,fan.trans core,Label,host,code,setup,base,swaps,pack,seed,loader,?_⟩
  intro c blocks root rows label band R enough x u S live fresh
  have clear (j : Fin T) (away : ∀ i, core (fan i) ≠ j) (lo : j.val < H+403) (cut : j.val ≠ H+43) :
      S.L j = [] ∧ S.R j = [] := by
    obtain ⟨l,right⟩ := fresh j away
    exact ⟨l,right.trans (Function.extend_apply' (sweepSeedWords c) (fun _ => []) j (fun ⟨i,h⟩ => off j lo cut i h))⟩
  have above (j : Fin T) (h : H ≤ j.val) : ∀ i, core (fan i) ≠ j := by
    intro i eq
    have v := congrArg Fin.val eq
    change (fan i).val = j.val at v
    omega
  have words i : S.R (ports i) = sweepSeedWords c i := by
    have high : H ≤ (ports i).val := by
      induction i using Fin.cases with
      | zero => change H ≤ H+43; omega
      | succ i => change H ≤ H+403+i.val; omega
    exact (fresh _ (above _ high)).2.trans (ports.injective.extend_apply (sweepSeedWords c) (fun _ => []) i)
  obtain ⟨z,F,t,y,exec,user,out,act,bill⟩ := run c blocks root rows label band R enough x u S live
    (fun i away => clear _ (fun j h => away j (core.injective h)) (by change i.val < _; omega)
      (by change i.val ≠ _; omega))
    (fun i => by
      apply Eq.trans _ (words i)
      apply congrArg S.R
      apply Fin.ext
      induction i using Fin.cases with
      | zero => change H+37+6 = H+43; omega
      | succ j => change H+37+7+(359+j.val) = H+403+j.val; omega)
    (fun i => clear _ (above _ (by change H ≤ H+i.val; omega)) (by change H+i.val < _; omega) (by change H+i.val ≠ _; omega))
    (fun i => clear _ (above _ (by change H ≤ H+37+7+i.val; omega)) (by change H+37+7+i.val < _; omega)
      (by change H+37+7+i.val ≠ _; omega))
    (fun i => (clear _ (above _ (by change H ≤ H+37+7+(353+i.val); omega)) (by change H+37+7+(353+i.val) < _; omega)
      (by change H+37+7+(353+i.val) ≠ _; omega)).2)
    (fun i => (clear _ (above _ (by change H ≤ H+37+i.val; omega)) (by change H+37+i.val < _; omega)
      (by change H+37+i.val ≠ _; omega)).2)
  exact ⟨z,F,t,y,exec,user,out,act,bill⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
