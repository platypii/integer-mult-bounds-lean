module

public import IntegerMultBounds.MathlibTM2.M6.BitWorkerRecordSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open Shared50ModularControl (prime)

local instance idleRecordModulus (w : ℕ) : NeZero (prime^(w+1)) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- The record loader's frame includes every tape of the idle worker, including
the owner tape shared by the two banks. -/
theorem idleRecordWorkerFrame [M8.Machine.Net] {H T : ℕ}
    (arena : Fin ((rowSwapBlock.tapes+35)+H) ↪ Fin T) (payload : Fin H)
    (S F : Stacks T prime) :
    let B := rowSwapBlock.tapes+35
    let ports := (Fin.castAddEmb H (n := B)).trans arena
    let owner := scheduledRecordPorts (Function.Embedding.refl (Fin B)) 24
    let worker := (Record.payloadBank owner payload).trans arena
    (∀ j, (∀ l, l.val ≠ 24 → ports l ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) →
    ∀ h, F.L (worker h) = S.L (worker h) ∧ F.R (worker h) = S.R (worker h) := by
  intro B ports owner worker frame h
  apply frame
  intro l ne eq
  have same := arena.injective eq
  change l.castAdd H = Record.payloadBank owner payload h at same
  by_cases shared : h = payload
  · subst h
    rw [Record.payloadBank_shared] at same
    exact ne (congrArg Fin.val same)
  · rw [Record.payloadBank_private _ _ _ shared] at same
    have val := congrArg Fin.val same
    simp only [Fin.val_castAdd, Fin.val_natAdd] at val
    omega

/-- Prepare the idle packer with its shared worker tapes and the exterior framed. -/
theorem prepareIdleWorker [M8.Machine.Net] {P U : Type} {T H Q : ℕ} (body : P → Pr P T Q prime U)
    (arena : Fin ((rowSwapBlock.tapes+35)+H) ↪ Fin T) (payload : Fin H) (source : Fin 3 → Fin T) (width tmp saved : Fin T) :
    let ports := (Fin.castAddEmb H (n := rowSwapBlock.tapes+35)).trans arena
    let owner := scheduledRecordPorts (Function.Embedding.refl _) 24
    let share := Record.payloadBank owner payload
    let bank := scheduledRecordPorts ports
    let small := (Fin.castLEEmb (by decide : 35 ≤ 59)).trans (Fin.castLEEmb swapHostFits)
    let slots := copyRecordTargets.trans small
    (∀ i, width ≠ bank i) → (∀ i j, ports (slots i) ≠ source j) →
    (∀ i, [source i,ports (slots i),tmp,saved].Nodup) →
    ∃ code, ∀ w W u (S : Stacks T prime),
      let M := prime^(w+1)
      ∀ x : Fin (M^128*W) → ZMod 2, RecordPayload (bank 24) (fun _ => blank) 0 x S →
      S.R (source 0) = binSyms M.size M → S.R (source 1) = binSyms W.size W → S.R (source 2) = binSyms 1 1 →
      S.R width = binSyms (w+1).size (w+1) →
      (∀ j, j.val ≠ 24 → S.L (ports j) = [] ∧ S.R (ports j) = []) → S.R tmp = [] → S.R saved = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (18*M.size+8*W.size+8*(w+1)+11*(w+1).size+53) ∧
        RecordReady (b := prime) (d := 128) (w := w) (W := W) bank M.size W.size [] SparseRoleCircuit.encode
          (fun _ => blank) (fun _ => blank) 0 0 x F ∧
        (∀ j : Fin (rowSwapBlock.tapes+35), 35 ≤ j.val → F.L (ports j) = [] ∧ F.R (ports j) = []) ∧
        (∀ h, F.L (arena (share h)) = S.L (arena (share h)) ∧ F.R (arena (share h)) = S.R (arena (share h))) ∧
        ∀ j, j ∉ Set.range arena → F.L j = S.L j ∧ F.R j = S.R j := by
  intro ports owner share bank small slots widthOff apart regs
  obtain ⟨code,load⟩ := loadWorkerRecordSeed body ports source width tmp saved widthOff apart regs
  refine ⟨code,?_⟩
  intro w W u S M x live modulus spectator unit atom vacant ht hs
  obtain ⟨z,F,n,exec,user,paid,stored,frame⟩ := load w W u S modulus spectator unit atom vacant ht hs
  let seed := moveRecordSeed w W [] [] []
  obtain ⟨ready,clear⟩ := moveRecordStacks (w := w) (W := W) [] (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  have keep (i : Fin 35) (ne : i ≠ 24) : F.L (bank i) = seed.L (small i) ∧ F.R (bank i) = seed.R (small i) :=
    stored (small i) (fun eq => ne (Fin.ext eq))
  have owner := frame (bank 24) (fun l ne eq => ne (congrArg Fin.val (ports.injective eq)))
  refine ⟨z,F,n,exec,user,paid,?_,?_,idleRecordWorkerFrame arena payload S F frame,
    fun j outside => frame j (fun l _ eq => outside ⟨l.castAdd H,eq⟩)⟩
  · refine ⟨(keep 2 (by decide)).2.trans ready.modulus,(keep 27 (by decide)).2.trans ready.width,
      (keep 28 (by decide)).2.trans ready.one,(keep 32 (by decide)).2.trans ready.padded,
      (congrArg List.length (keep 33 (by decide)).2).trans ready.clock,(keep 34 (by decide)).2.trans ready.archive,?_,?_,?_⟩
    · intro i hi
      have ne : i ≠ 24 := fun eq => (by decide : (24 : Fin 35) ∉ shearWork) (eq ▸ hi)
      rw [(keep i ne).1,(keep i ne).2]
      exact ready.scratch i hi
    · intro k
      rw [owner.1,owner.2]
      simpa only [List.map_ofFn] using live k
    · intro k
      rw [(keep 25 (by decide)).1,(keep 25 (by decide)).2]
      exact ready.dst k
  · intro j hj
    obtain ⟨l,r⟩ := stored j (by omega)
    exact ⟨l.trans (clear j hj).1,r.trans (clear j hj).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
