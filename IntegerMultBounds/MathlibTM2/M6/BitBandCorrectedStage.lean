module

public import IntegerMultBounds.MathlibTM2.M6.BitBandPreparedStage
public import IntegerMultBounds.MathlibTM2.M6.BitCompactBandStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Apply both coordinate corrections around the seeded stage, with the inner directory charge preserved. -/
theorem placedBandStage {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (t space : ℕ) (fan : Fin (142081+2) ↪ Fin t) (P : Type) (body : P → Pr P t Q prime U)
      (seed : CutoffNodeInput → Stacks t prime) (setup : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ),
      LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells seed ∧
      ∀ {T K : ℕ} (mid : Fin t ↪ Fin T) (entry ret : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (caller : Fin 6 ↪ Fin T),
      let outer := mid.trans (Fin.castAddEmb (24+K))
      let live := fan.trans outer
      space ≤ K → (∀ i j, entry i ≠ mid j) → (∀ i j, ret i ≠ mid j) →
      (∀ i j, caller i ≠ mid j) → (∀ i j, entry i ≠ caller j) →
      (∀ i j, ret i ≠ caller j) → (∀ i j, ret i ≠ entry j) →
      ∃ (code : Pr P (T+(24+K)) Q prime U) (rate coreRate : ℕ),
      ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      ∀ (x : Fin 142081 → Fin ((prime^(c.w+1))^16*c.stageWidth) → ZMod 2) u S, HelperFan live x S →
      (∀ j, (∀ i, fan i ≠ j) → S.L (outer j) = (seed c).L j ∧ S.R (outer j) = (seed c).R j) →
      (∀ i : Fin 6, S.R ((caller i).castAdd _) = (compactDimensionSeed c).R (i.castAdd 1)) →
      (∀ i, i.val ≠ 24 → S.L ((entry i).castAdd _) = [] ∧ S.R ((entry i).castAdd _) = []) →
      (∀ i, i.val ≠ 24 → S.L ((ret i).castAdd _) = [] ∧ S.R ((ret i).castAdd _) = []) →
      (∀ j : Fin (24+K), S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ z F m y, Exec (fun f => embProg outer id (body f)) code (mk u S) m (mk z F) ∧
        z.user = u.user ∧ HelperFan live y F ∧
        (∀ j, sweepRoles n 0 j (sweepView c.sweepVolume y) = (Piece.stage n).run (sweepRoles n 0 j (sweepView c.sweepVolume x))) ∧
        ∀ js, js.Nodup → m+tapeCharge cleanupWeight (frameSlots live) F+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+(rate*c.cells+coreRate*LeafCore.coreCost c.cells (c.w+1)+
          bandStagePrice n D R pack setup base swaps c)+
          tapeCharge cleanupWeight (frameSlots live) S := by
  obtain ⟨q,build⟩ := seededBandStage (U := U) n
  obtain ⟨r,k,charts⟩ := correctedFanWorkerWithReserve n
  refine ⟨max q r,?_⟩
  intro Q fits
  obtain ⟨minimum,leaf,compile⟩ := build ((le_max_left ..).trans fits)
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨t,fan,P,body,worker,setup,base,swaps,pack,seed,load,stage⟩ := compile D large
  refine ⟨t,k,fan,P,body,seed,setup,base,swaps,pack,load,?_⟩
  intro T K mid entry ret caller outer live room ea ra ca ec rc re
  obtain ⟨code,rate,coreRate,run⟩ := charts body worker fan (frameSlots fan) (frameSlots_nodup fan) mid entry ret caller
    ((le_max_right ..).trans fits) room ea ra ca ec rc re
  refine ⟨code,rate,coreRate,?_⟩
  intro c blocks root rows label band R enough x u S ready stock dims vacant fresh free
  let price := bandStagePrice n D R pack setup base swaps c
  have pos : 0 < c.stageWidth := Nat.pos_of_mul_pos_left (c.stageCells ▸
    (show 0 < c.cells from Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
      (Nat.mul_pos c.idlePositive (by decide))))
  obtain ⟨z,F,m,y,exec,user,bill,out,act⟩ := run c.w c.B c.stageFactor pos price (seed c) (by
    intro data v D inFan privateTapes
    obtain ⟨z,F,m,y,exec,user,out,act,cost⟩ := stage c blocks root rows label band R enough data v D inFan privateTapes
    exact ⟨z,F,m,y,exec,user,cost,out,act⟩) x u S ready stock
    (dims 0) (dims 1) (dims 2) (dims 3) (dims 4) (dims 5) vacant fresh free
  refine ⟨z,F,m,y,exec,user,out,?_,?_⟩
  · exact correctedSweepRead n c.sweepVolume x y act
  have slots : (frameSlots fan).map outer = frameSlots live := by
    simp [frameSlots,live,List.map_reverse,Function.comp_def]
  intro js nd
  have h := bill js nd
  change m+_+_ ≤ _+(rate*((prime^(c.w+1))^16*c.stageWidth)+coreRate*LeafCore.coreCost
    ((prime^(c.w+1))^16*c.stageWidth) (c.w+1)+price)+_ at h
  dsimp only [outer] at slots
  simpa only [slots,c.stageCells] using h

private theorem recordBandStage {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (t : ℕ) (fan : Fin (142081+2) ↪ Fin t),
    ∃ (T : ℕ) (mid : Fin t ↪ Fin T) (source : Fin 10 ↪ Fin T) (P : Type) (host : P → Pr P T Q prime U)
      (code : Pr P T Q prime U) (seed : CutoffNodeInput → Stacks t prime)
      (rate coreRate : ℕ) (setup : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ),
      LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells seed ∧
      (∀ i j, mid i ≠ source j) ∧
      ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      ∀ (x : Fin 142081 → Fin ((prime^(c.w+1))^16*c.stageWidth) → ZMod 2) u S, HelperFan (fan.trans mid) x S →
      (∀ j, (∀ i, fan i ≠ j) → S.L (mid j) = (seed c).L j ∧ S.R (mid j) = (seed c).R j) →
      (∀ i, S.R (source i) = sweepSeedWords c i) →
      (∀ j, (∀ i, mid i ≠ j) → (∀ i, source i ≠ j) → S.L j = [] ∧ S.R j = []) →
      ∃ z F m y, Exec host code (mk u S) m (mk z F) ∧ z.user = u.user ∧ HelperFan (fan.trans mid) y F ∧
        (∀ j, sweepRoles n 0 j (sweepView c.sweepVolume y) = (Piece.stage n).run (sweepRoles n 0 j (sweepView c.sweepVolume x))) ∧
        ∀ js, js.Nodup → m+tapeCharge cleanupWeight (frameSlots (fan.trans mid)) F+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+(rate*c.cells+coreRate*LeafCore.coreCost c.cells (c.w+1)+
          bandStagePrice n D R pack setup base swaps c)+
          tapeCharge cleanupWeight (frameSlots (fan.trans mid)) S := by
  obtain ⟨q,build⟩ := placedBandStage (U := U) n
  refine ⟨max q ((fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)),?_⟩
  intro Q fits
  obtain ⟨minimum,leaf,compile⟩ := build ((le_max_left ..).trans fits)
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨t,k,fan,P,body,seed,setup,base,swaps,pack,loader,charts⟩ := compile D large
  let b := rowSwapBlock.tapes+35
  let h := t+b+b
  let T := h+353+6+7+9
  let ext := Fin.castAddEmb (24+k) (n := T)
  let mid : Fin t ↪ Fin T := chartSlice 0 (by dsimp [T,h]; omega)
  let entry : Fin b ↪ Fin T := chartSlice t (by dsimp [T,h]; omega)
  let ret : Fin b ↪ Fin T := chartSlice (t+b) (by dsimp [T,h]; omega)
  let ar : Fin 353 ↪ Fin T := chartSlice h (by dsimp [T]; omega)
  let flat : Fin 6 ↪ Fin T := chartSlice (h+353) (by dsimp [T]; omega)
  let dims : Fin 7 ↪ Fin T := chartSlice (h+359) (by dsimp [T]; omega)
  let src : Fin 10 ↪ Fin T := chartSlice (h+365) (by dsimp [T]; omega)
  let caller := (Fin.castAddEmb 1 (n := 6)).trans dims
  let host := fun f => embProg (mid.trans ext) id (body f)
  obtain ⟨work,r,cr,run⟩ := charts (K := k) mid entry ret caller le_rfl
    (by intro i j eq; have v := congrArg Fin.val eq; change t+i.val = 0+j.val at v; omega)
    (by intro i j eq; have v := congrArg Fin.val eq; change t+b+i.val = 0+j.val at v; omega)
    (by intro i j eq; have v := congrArg Fin.val eq; change h+359+i.val = 0+j.val at v; simp only [h] at v; omega)
    (by intro i j eq; have v := congrArg Fin.val eq; change t+i.val = h+359+j.val at v; simp only [h] at v; omega)
    (by intro i j eq; have v := congrArg Fin.val eq; change t+b+i.val = h+359+j.val at v; simp only [h] at v; omega)
    (by intro i j eq; have v := congrArg Fin.val eq; change t+b+i.val = t+j.val at v; omega)
  obtain ⟨prep,a,prepare⟩ := loadCompactDimensions host (ar.trans ext) (flat.trans ext) (dims.trans ext)
    (fun i => ext (src i.succ)) (by intro i j eq; have v := congrArg Fin.val eq; change h+i.val = h+365+(j.val+1) at v; dsimp only [h] at v; omega)
    ((le_max_right ..).trans fits) (by intro i j eq; have v := congrArg Fin.val eq; change h+353+i.val = h+j.val at v; dsimp only [h] at v; omega) (by intro i j eq; have v := congrArg Fin.val eq; change h+359+i.val = h+j.val at v; dsimp only [h] at v; omega) (by intro i j eq; have v := congrArg Fin.val eq; change h+353+i.val = h+359+j.val at v; dsimp only [h] at v; omega)
  refine ⟨t,fan,_,mid.trans ext,src.trans ext,P,host,prep.seq work,seed,2*a+r,cr,setup,base,swaps,pack,loader,
    by intro i j eq; have v := congrArg Fin.val eq; change 0+i.val = h+365+j.val at v; dsimp only [h] at v; omega,?_⟩
  intro c blocks root rows label band R enough x u S live stock words blank
  have clear (j : Fin T) (lo : t ≤ j.val) (hi : j.val < h+365) := blank (ext j)
    (fun i eq => by have v := congrArg Fin.val (ext.injective eq); change 0+i.val = j.val at v; omega)
    (fun i eq => by have v := congrArg Fin.val (ext.injective eq); change h+365+i.val = j.val at v; omega)
  obtain ⟨v,D,m,start,user,paid,_,dim,_,_,frame⟩ := prepare c u S (fun i => words i.succ)
    (fun i => clear _ (by change t ≤ h+i.val; dsimp [h]; omega) (by change h+i.val < _; omega))
    (fun i => (clear _ (by change t ≤ h+353+i.val; dsimp [h]; omega) (by change h+353+i.val < _; omega)).2)
    (fun i => (clear _ (by change t ≤ h+359+i.val; dsimp [h]; omega) (by change h+359+i.val < _; omega)).2)
    (by apply Eq.trans _ (words 0); apply congrArg S.R; apply congrArg ext; apply Fin.ext; change h+359+6 = h+365+0; omega)
  have kept (j : Fin T) (before : j.val < h) := frame (ext j)
    (fun i eq => by have v := congrArg Fin.val (ext.injective eq); change h+i.val = j.val at v; omega)
    (fun i eq => by have v := congrArg Fin.val (ext.injective eq); change h+353+i.val = j.val at v; omega)
    (fun i eq => by have v := congrArg Fin.val (ext.injective eq); change h+359+i.val = j.val at v; omega)
  have core i := kept (mid i) (by change 0+i.val < h; dsimp [h,b]; omega)
  have ready : HelperFan (fan.trans (mid.trans ext)) x D := by
    intro i j
    change _ = readAt _ (D.L (ext (mid (fan i)))) (D.R (ext (mid (fan i)))) _
    rw [(core _).1,(core _).2]
    exact live i j
  have clean (j : Fin T) (lo : t ≤ j.val) (hi : j.val < h) :=
    And.intro ((kept j hi).1.trans (clear j lo (by omega)).1) ((kept j hi).2.trans (clear j lo (by omega)).2)
  have off (i : Fin (24+k)) (j : Fin T) : ext j ≠ i.natAdd T := by
    intro eq
    have v := congrArg Fin.val eq
    change j.val = T+i.val at v
    omega
  obtain ⟨z,F,l,y,finish,last,out,act,bill⟩ := run c blocks root rows label band R enough x v D ready
    (fun i away => ⟨(core i).1.trans (stock i away).1,(core i).2.trans (stock i away).2⟩)
    (fun i => dim (i.castAdd 1))
    (fun i _ => clean _ (by change t ≤ t+i.val; omega) (by change t+i.val < h; dsimp [h]; omega))
    (fun i _ => clean _ (by change t ≤ t+b+i.val; omega) (by change t+b+i.val < h; dsimp [h]; omega))
    (fun i => by
      have keep := frame _ (fun _ => off i _) (fun _ => off i _) (fun _ => off i _)
      have free := blank _ (fun _ => off i _) (fun _ => off i _)
      exact ⟨keep.1.trans free.1,keep.2.trans free.2⟩)
  refine ⟨z,F,m+l,y,start.seq finish,last.trans user,out,act,?_⟩
  intro js nd
  let slots := frameSlots (fan.trans (mid.trans ext))
  have p := paid js nd
  have f := paid slots (frameSlots_nodup _)
  change m+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+a*c.cells at p
  change m+tapeCharge cleanupWeight slots D ≤ tapeCharge cleanupWeight slots S+a*c.cells at f
  have total := bill js nd
  change l+tapeCharge cleanupWeight slots F+_ ≤ _+_+tapeCharge cleanupWeight slots D at total
  change m+l+tapeCharge cleanupWeight slots F+_ ≤ _+_+tapeCharge cleanupWeight slots S
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

/-- The corrected stage with a single loadable seed for its node-facing tapes. -/
theorem correctedBandStage {U : Type} (n : Fin 9) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leaf : ℝ, ∀ D, minimum ≤ D →
    ∃ (T : ℕ) (fan : Fin (142081+2) ↪ Fin T) (Label : Type) (host : Label → Pr Label T Q prime U)
      (code : Pr Label T Q prime U) (rate coreRate : ℕ) (setup : ℕ) (base swaps : StageRun → ℕ) (pack : ℝ) (seed : CutoffNodeInput → Stacks T prime),
      LoadsPackedSeed nodeSeedWords CutoffNodeInput.cells seed ∧ ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff → ∀ R, leaf ≤ R →
      ∀ (x : Fin 142081 → Fin ((prime^(c.w+1))^16*c.stageWidth) → ZMod 2) u S, HelperFan fan x S →
      (∀ j, (∀ i, fan i ≠ j) → S.L j = (seed c).L j ∧ S.R j = (seed c).R j) →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧ HelperFan fan y F ∧
        (∀ j : Fin (c.B*prime^(64*((c.w+1)*64))*c.stageFactor),
          sweepRoles n 0 j (sweepView c.sweepVolume y) =
            (Piece.stage n).run (sweepRoles n 0 j (sweepView c.sweepVolume x))) ∧
        ∀ js : List _, js.Nodup → t+tapeCharge cleanupWeight (frameSlots fan) F+tapeCharge cleanupWeight js F ≤
          tapeCharge cleanupWeight js S+(rate*c.cells+coreRate*LeafCore.coreCost c.cells (c.w+1)+
          bandStagePrice n D R pack setup base swaps c)+
          tapeCharge cleanupWeight (frameSlots fan) S := by
  classical
  obtain ⟨q,build⟩ := recordBandStage (U := U) n
  refine ⟨q,?_⟩
  intro Q fits
  obtain ⟨minimum,leaf,compile⟩ := build fits
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨t,fan,T,mid,src,P,host,code,inner,r,k,setup,base,swaps,pack,install,apart,run⟩ := compile D large
  obtain ⟨seed,load,read⟩ := loadSweepWorkerSeed fan mid src apart install
  refine ⟨T,fan.trans mid,P,host,code,r,k,setup,base,swaps,pack,seed,load,?_⟩
  intro c blocks root rows label band R enough x u S live fresh
  obtain ⟨worker,words,blank⟩ := read c S fresh
  exact run c blocks root rows label band R enough x u S live worker words blank

end IntegerMultBounds.MathlibTM2.M6.BitNode
