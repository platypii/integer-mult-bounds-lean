module

public import IntegerMultBounds.MathlibTM2.M6.BitBandCopyWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- Initialize the window workspaces and execute all COPY lifecycles on the shared owners. -/
theorem selectedBandCopySweep {U : Type} (stage : Fin 9) (run : StageRun) :
    let J := Fin Copy.lifecycles.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (N : ℕ) (fan : Fin (142081+2) ↪ Fin N) (R : Type) (host : R → Pr R N Q prime U)
        (code : Pr R N Q prime U) (setup : Pr Empty (N+7) Q prime U) (rate base swaps : J → ℕ),
      ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
      ∀ shared : Stacks (142081+2) prime, ∃ prepared : Stacks N prime, embStk fan prepared = shared ∧
      PhaseSeedExec setup fan Copy.lifecycles.length p prepared ∧
      let V := (prime^(p.w+1))^16*p.stageWidth
      let bill := fun j : J =>
        let child := scheduledChild prime p.node (copyChildPosition (stage,run,j))
        cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child+
          rate j*V+(base j+swaps j*swapVolumeRate p.w)*V+653
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
        (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
        ∃ z F t out, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
            ((List.ofFn bill).sum+1+tapeCharge cleanupWeight (frameSlots fan) S) ∧
          HelperFan fan out F ∧ InvocationComponentEffect stage run (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor 1 x out := by
  intro J
  classical
  obtain ⟨states,compile⟩ := selectedBandCopyWindows (U := U) stage run
  refine ⟨states,?_⟩
  intro Q enough
  obtain ⟨minimum,leaf,build⟩ := compile enough
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨T,fits,H,place,owners,layout,P,body,code,rate,base,swaps,owned,block⟩ := build D large
  obtain ⟨N,fan,bank,atOwner,cover,prepare,apart⟩ := copyWindowBanks H owners
  let host := fun g : (j : J) × P j => embProg (bank g.1) (Sigma.mk g.1) (body g.1 g.2)
  let placed := fun j => embProg (bank j) (Sigma.mk j) (code j)
  obtain ⟨setup,load⟩ := allocatedPhaseSeed (Q := Q) (U := U) H (fun j => (Fin.castLEEmb fits).trans (place j))
    layout owners owned fan bank cover apart
  refine ⟨N,fan,_,host,(List.finRange _).foldr (fun j tail => (placed j).seq tail) (.act .done),
    setup,rate,base,swaps,?_⟩
  intro p blocks root rows label band shared
  let seed := fun j => (layout j).seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff)
  obtain ⟨prepared,view,initial⟩ := prepare shared seed
  refine ⟨prepared,view,load p prepared initial,?_⟩
  intro V bill x u S ready fresh
  let saved := fun j (E : Stacks N prime) => ∀ l, (∀ h, owners j h ≠ l) →
    E.L (bank j l) = (seed j).L l ∧ E.R (bank j l) = (seed j).R l
  let stock := fun E : Stacks N prime => tapeCharge cleanupWeight (frameSlots fan) E
  have project j (E : Stacks N prime) : embStk (owners j) (embStk (bank j) E) = embStk fan E := by
    simp only [embStk,Function.comp_def,atOwner]
  have charge j (E : Stacks N prime) : tapeCharge cleanupWeight (frameSlots (owners j)) (embStk (bank j) E) = stock E := by
    simp [stock,tapeCharge,frameSlots,List.map_reverse,Function.comp_def,embStk,atOwner]
  have sweep := commonWindows_exec (w := p.w+1) (B := (prime^(p.w+1))^112*p.B) (K := p.stageFactor)
    true host stage run.1 run.2 fan saved bill placed stock (fun j => by
      intro data v E live privateSeed
      obtain ⟨q,G,m,out,localRun,same,bound,done,effect⟩ := block p blocks j root rows label band data
        (embDn (bank j) v) (embStk (bank j) E) (by simpa only [HelperFan,project,CutoffNodeInput.stageWidth] using live) privateSeed
      obtain ⟨z,F,exec,_,user,projection,off⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
        (bank j).injective (fun _ => rfl) localRun v rfl E rfl
      rw [← projection] at bound done
      rw [charge,charge] at bound
      refine ⟨z,F,m,out,exec,CleanupBound.place (bank j) off bound,user.trans same,?_,effect,?_⟩
      · simpa only [HelperFan,project,CutoffNodeInput.stageWidth] using done
      · intro i ne keep l h
        obtain ⟨left,right⟩ := off (bank i l) ((apart i l h).2 j ne.symm)
        exact ⟨left.trans (keep l h).1,right.trans (keep l h).2⟩)
  obtain ⟨z,F,t,out,exec,paid,user,done,effect⟩ := sweep x u S ready (fun j l h => by
    obtain ⟨left,right⟩ := fresh _ (apart j l h).1
    exact ⟨left.trans (initial j l h).1,right.trans (initial j l h).2⟩)
  exact ⟨z,F,t,out,exec,user,paid,done,effect⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
