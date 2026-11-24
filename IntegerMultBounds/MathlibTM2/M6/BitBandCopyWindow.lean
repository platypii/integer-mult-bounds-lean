module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseMovePlacement

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

private theorem fanoutCharge (V targets scale price rate R route stock : ℕ) (empty : Bool) :
    let cost := 76*(targets+2)*V*scale+12
    price+(rate+R)*V+route+341+13*cost+(if empty then 0 else 13*cost)+stock ≤
      price+(rate+(R+26*(76*(targets+2)*scale)))*V+route+653+stock := by
  intro cost
  have bound : (if empty then 0 else 13*cost) ≤ 13*cost := by split <;> omega
  calc
    _ ≤ price+(rate+R)*V+route+341+13*cost+13*cost+stock := by omega
    _ = _ := by dsimp [cost]; ring

/-- Load the COPY source, convert the temporary owner, add to the targets, and erase the helper. -/
theorem routedCopyFanout (stage : Fin 9) (run : StageRun) (j : Fin Copy.lifecycles.length) :
    let _ := BinaryRadixEqualShared.supplierNet
    ∃ states : ℕ, ∀ {T : ℕ} (fits : rowSwapBlock.tapes+35 ≤ T),
    ∃ (H : ℕ) (place : Fin T ↪ Fin H) (fan : Fin (142081+2) ↪ Fin H)
      (layout : WorkerBasisLayout ((Fin.castLEEmb fits).trans place)),
    layout.OwnerTapes fan ∧
    ∀ {P U : Type} {Q : ℕ} (body : P → Pr P T Q prime U) (entry : P), states ≤ Q →
    let host := embTab place body
    ∃ (code : Pr P H Q prime U) (localRate : ℕ),
    ∀ (p : CutoffNodeInput) blocks D leafRate rate base swaps,
    RoutedBandChild (copyChildPosition (stage,run,j)) (Copy.life0.sourceFrame,0) fits body entry D leafRate rate base swaps p blocks →
    p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
    let V := (prime^(p.w+1))^16*p.stageWidth
    let child := scheduledChild prime p.node (copyChildPosition (stage,run,j))
    let price := cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child
    let seed := layout.seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff)
    ∀ (data : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan data S →
      (∀ l, (∀ i, fan i ≠ l) → S.L l = seed.L l ∧ S.R l = seed.R l) →
      ∃ z F t out, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
          (price+(rate+localRate)*V+(base+swaps*swapVolumeRate p.w)*V+653+
            tapeCharge cleanupWeight (frameSlots fan) S) ∧
        HelperFan fan out F ∧ CopyFanoutEffect stage run.1 run.2 Copy.lifecycles[j.val]
          (List.getElem_mem _) (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor data out := by
  intro inst
  let life := Copy.lifecycles[j.val]
  have scheduled : life ∈ Copy.lifecycles := List.getElem_mem _
  obtain ⟨q,s,load,finish,fanout⟩ := copyFanoutWithFrame stage run.1 run.2 life scheduled
  obtain ⟨states,build⟩ := routedCopyConversion stage run j
  refine ⟨max states (max q s),?_⟩
  intro T fits
  obtain ⟨A,B,H,place,fan,a,b,layout,owned,seeded,compile⟩ := build fits
  refine ⟨H,place,fan,layout,owned,?_⟩
  intro P U Q body entry capacity host
  obtain ⟨room,rest⟩ := max_le_iff.mp capacity
  obtain ⟨left,right⟩ := max_le_iff.mp rest
  obtain ⟨convert,R,work⟩ := compile body entry room
  let fee := 76*(life.targets.length+2)*142088
  refine ⟨(embProg fan Empty.elim (foreign (liftQ load left))).seq
    (convert.seq (embProg fan Empty.elim (foreign (liftQ finish right)))),R+26*fee,?_⟩
  intro p blocks D leafRate rate base swaps worker root rows label band V child price seed data u S live frame
  have positive : 0 < V := by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  let budget := price+(rate+R)*V+(base+swaps*swapVolumeRate p.w)*V+341
  obtain ⟨z,F,t,exec,paid,user,out,_⟩ := fanout fan (frameSlots fan) (frameSlots_nodup fan) left right
    host convert budget true (fun _ => False) data (Nat.pos_of_mul_pos_left positive) u S live (by as_aux_lemma =>
      intro v E loaded kept
      obtain ⟨y,G,m,word,runW,same,cost,represented,read⟩ := work p blocks D leafRate rate base swaps
        worker root rows label band _ v E loaded seed (seeded p) (by
          intro k off
          exact ⟨(kept k off).1.trans (frame k off).1,(kept k off).2.trans (frame k off).2⟩)
      exact ⟨y,G,m,word,runW,cost,same,by simpa only [HelperFan,Function.update_idem] using represented,
        by simpa only [Function.update_self] using read,fun _ h => h.elim⟩)
  refine ⟨z,F,t,_,exec,user,?_,out,copyFanout_effect stage run.1 run.2 life scheduled (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor data⟩
  exact workerCost.weaken paid (fanoutCharge V life.targets.length 142088 price rate R
    ((base+swaps*swapVolumeRate p.w)*V) (tapeCharge cleanupWeight (frameSlots fan) S) (frameSlots fan).isEmpty)

/-- All nine selected windows run their actual child workers with one state capacity. -/
theorem selectedBandCopyWindows {U : Type} (stage : Fin 9) (run : StageRun) :
    let _ := BinaryRadixEqualShared.supplierNet
    let J := Fin Copy.lifecycles.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (T : ℕ) (fits : rowSwapBlock.tapes+35 ≤ T) (H : J → ℕ)
        (place : ∀ j, Fin T ↪ Fin (H j)) (fan : ∀ j, Fin (142081+2) ↪ Fin (H j))
        (layout : ∀ j, WorkerBasisLayout ((Fin.castLEEmb fits).trans (place j)))
        (P : J → Type) (host : ∀ j, P j → Pr (P j) (H j) Q prime U)
        (code : ∀ j, Pr (P j) (H j) Q prime U) (rate base swaps : J → ℕ),
      (∀ j, (layout j).OwnerTapes (fan j)) ∧
      ∀ (p : CutoffNodeInput) blocks (j : J), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
    let V := (prime^(p.w+1))^16*p.stageWidth
    let child := scheduledChild prime p.node (copyChildPosition (stage,run,j))
    let price := cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child
    let seed := (layout j).seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff)
    ∀ (data : Fin 142081 → Fin V → ZMod 2) u S, HelperFan (fan j) data S →
      (∀ l, (∀ i, fan j i ≠ l) → S.L l = seed.L l ∧ S.R l = seed.R l) →
      ∃ z F t out, Exec (host j) (code j) (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots (fan j)) F)
          (price+rate j*V+(base j+swaps j*swapVolumeRate p.w)*V+653+
            tapeCharge cleanupWeight (frameSlots (fan j)) S) ∧
        HelperFan (fan j) out F ∧ CopyFanoutEffect stage run.1 run.2 Copy.lifecycles[j.val]
          (List.getElem_mem _) (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor data out := by
  intro inst J
  classical
  obtain ⟨core,compile⟩ := selectedRoutedBandCopies (U := U) stage run
  choose need build using fun j : J => routedCopyFanout stage run j
  refine ⟨max core (Finset.univ.sup need),?_⟩
  intro Q enough
  obtain ⟨minimum,leaf,workers⟩ := compile ((le_max_left ..).trans enough)
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨T,fits,P,table,rate,base,swaps,worker⟩ := workers D large
  choose H place fan layout owned install using fun j => build j fits
  have room (j : J) : need j ≤ Q :=
    (Finset.le_sup (s := Finset.univ) (f := need) (Finset.mem_univ j)).trans ((le_max_right ..).trans enough)
  choose code localRate execute using fun j => install j (table j) none (room j)
  exact ⟨T,fits,H,place,fan,layout,fun j => Option (P j),fun j => embTab (place j) (table j),
    code,fun j => rate+localRate j,base,swaps,owned,fun p blocks j =>
      execute j p blocks D leaf rate (base j) (swaps j) (worker p blocks j)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
