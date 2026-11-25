module

public import IntegerMultBounds.MathlibTM2.M6.BitRowCopyFanout

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopySweep

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-! Prepare both private basis banks once for any incoming shared owner data. -/
theorem preparedRowCopyFanout {P U : Type} {T L Q : ℕ}
    (table : P → Pr P (((rowSwapBlock.tapes+35)+T)) Q prime U) (code : Pr P (L+2) Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin (((rowSwapBlock.tapes+35)+T))) (src : Fin (((rowSwapBlock.tapes+35)+T))) (share : Fin T ↪ Fin (((rowSwapBlock.tapes+35)+T)))
    (embed : Fin (((rowSwapBlock.tapes+35)+T)) ↪ Fin L) (fan : Fin (142081+2) ↪ Fin L)
    (A B' : List (FlatCoordinateSchedule.Op 16)) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L)
    (stage : Fin 9) (phase : StageRun) (j : CopyIndex) (available : Stacks T prime → Prop)
    (p : CutoffNodeInput) (price setup swaps rate basisRate : ℕ)
    (layout : CopyBasisSeedLayout embed fan A B' a b)
    (run : RowCopyFanoutEffect table code ports src share embed fan A B' a b stage phase j available p price setup swaps rate basisRate) :
    let ext := Fin.castAddEmb 2 (n := L)
    let full := fan.trans ext
    let helper := Fin.last 142080
    let life := Copy.lifecycles[j.val]'j.isLt
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let ready := fun (record : List (Fin (prime+4))) (dest : ℤ → Fin 4) (q : ℤ) => RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks (((rowSwapBlock.tapes+35)+T)) prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
    let V := M^16*W
    ∀ worker, ∃ prepared : Stacks (L+2) prime,
      embStk embed (embStk ext prepared) = worker ∧
      ∀ record dest q initial (x : Fin 142081 → Fin V → ZMod 2) u initialStacks,
        ready record dest q initial worker → clean worker → available (embStk share worker) →
        HelperFan full x initialStacks →
        (∀ k, (∀ j, full j ≠ k) → initialStacks.L k = prepared.L k ∧ initialStacks.R k = prepared.R k) →
        cleanupWeight (initialStacks.L (full (helper.castAdd 2))) (initialStacks.R (full (helper.castAdd 2))) ≤ 2*V+4 →
        let loadCost := 75*V*142088+6
        let localCost := 76*(life.targets.length+2)*V*142088+12
        ∃ z F n out, Exec (fun j => embProg ext id (embProg embed id (table j))) code (mk u initialStacks) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound initialStacks F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
            basisRate*V+390+39*loadCost+13*localCost+22*V+35) ∧
          HelperFan full out F ∧ cleanupWeight (F.L (full (helper.castAdd 2))) (F.R (full (helper.castAdd 2))) = 2*V+4 ∧
          (∀ j : Fin 2, F.L (j.natAdd L) = [] ∧ F.R (j.natAdd L) = []) ∧ CopyFanoutEffect stage phase.1 phase.2 life (List.getElem_mem ..)
            (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x out := by
  intro ext full helper life W M inst ready clean V worker
  obtain ⟨_,_,_,_,_,_,_,seed⟩ := layout
  obtain ⟨prepared,view,pre,post,empty,_⟩ := seed (p.w+1) W worker
  refine ⟨prepared,view,?_⟩
  intro record dest q initial x u S stored free controls live frame compact
  exact run record dest q initial x u S prepared empty (view ▸ stored) (view ▸ free)
    (view ▸ controls) pre post live frame compact

/-- Run all selected COPY windows on one owner bank, with the sum of their actual charges. -/
theorem preparedRowCopySweep {P U : Type} {T Q : ℕ}
    (stage : Fin 9) (phase : StageRun)
    (table : P → Pr P ((rowSwapBlock.tapes+35)+T) Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin ((rowSwapBlock.tapes+35)+T))
    (src : Fin ((rowSwapBlock.tapes+35)+T)) (share : Fin T ↪ Fin ((rowSwapBlock.tapes+35)+T))
    (L : CopyIndex → ℕ) (embed : ∀ j, Fin ((rowSwapBlock.tapes+35)+T) ↪ Fin (L j))
    (owners : ∀ j, Fin (142081+2) ↪ Fin (L j))
    (A B : CopyIndex → List (FlatCoordinateSchedule.Op 16))
    (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin (L j))
    (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin (L j))
    (code : ∀ j, Pr P (L j+2) Q prime U)
    (layout : ∀ j, CopyBasisSeedLayout (embed j) (owners j) (A j) (B j) (a j) (b j)) :
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (program : Pr R G Q prime U),
    ∀ (p : CutoffNodeInput) (available : Stacks T prime → Prop) (price setup swaps rate basisRate : CopyIndex → ℕ),
    (∀ j, RowCopyFanoutEffect table (code j) ports src share (embed j) (owners j) (A j) (B j)
      (a j) (b j) stage phase j available p (price j) (setup j) (swaps j) (rate j) (basisRate j)) →
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    let helper := (Fin.last 142080).castAdd 2
    let bill := fun j : CopyIndex => price j+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      basisRate j*V+390+39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
    ∀ (worker : Stacks ((rowSwapBlock.tapes+35)+T) prime) record dest q initial,
    RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q initial worker →
    (∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → worker.L (ports k) = [] ∧ worker.R (ports k) = []) →
    available (embStk share worker) → ∀ ownersIn, ∃ prepared : Stacks G prime,
    embStk fan prepared = ownersIn ∧ ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ k, (∀ i, fan i ≠ k) → S.L k = prepared.L k ∧ S.R k = prepared.R k) →
    cleanupWeight (S.L (fan helper)) (S.R (fan helper)) ≤ 2*V+4 →
    ∃ z F t y, Exec body program (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((List.ofFn bill).sum+1) ∧ HelperFan fan y F ∧
      cleanupWeight (F.L (fan helper)) (F.R (fan helper)) ≤ 2*V+4 ∧
      InvocationComponentEffect stage phase (p.w+1) (M^112*p.B) p.stageFactor 1 x y := by
  classical
  let ext := fun j : CopyIndex => Fin.castAddEmb 2 (n := L j)
  obtain ⟨G,fan,R,body,program,_,_,_,sweep⟩ := sharedCompactCopyWindows stage phase
    (fun j => L j+2) (fun j => (owners j).trans (ext j)) (fun _ => P)
    (fun j i => embProg (ext j) id (embProg (embed j) id (table i))) code
  refine ⟨G,fan,R,body,program,?_⟩
  intro p available price setup swaps rate basisRate runs W M inst V helper bill worker record dest q initial stored clean controls ownersIn
  choose seeds view execute using fun j => preparedRowCopyFanout table (code j) ports src share
    (embed j) (owners j) (A j) (B j) (a j) (b j) stage phase j available p (price j) (setup j)
    (swaps j) (rate j) (basisRate j) (layout j) (runs j) worker
  obtain ⟨prepared,shared,_,windows⟩ := sweep seeds ownersIn
  refine ⟨prepared,shared,windows (p.w+1) (M^112*p.B) p.stageFactor bill ?_⟩
  intro j x u S live frame compact
  obtain ⟨z,F,t,y,run,user,paid,out,stock,_,effect⟩ :=
    execute j record dest q initial x u S stored clean controls live frame compact
  exact ⟨z,F,t,y,run,user,paid,out,stock.le,effect⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
