module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledMoveSeedHeaders
public import IntegerMultBounds.MathlibTM2.M6.BitPackedMoveCaller
public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandSupplier

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Build the scheduled child's headers and split its serialized parent record.
Call the shared dispatcher on the packed rows and all twelve child headers,
then merge the returned rows into one represented word. -/
theorem scheduledMoveSplit {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (regs : Fin 39 ↪ Fin T) (fields : Fin 6 → Fin T) (count : Fin 9 ↪ Fin T)
    (bank : Fin (intervalSplitTapes+1) ↪ Fin T) (payload tmp buf : Fin T)
    (dst : Fin (142081+2) ↪ Fin T)
    (disjoint : ∀ j k, bank (moveReturnPorts j) ≠ childReturnFan dst k)
    (i : Fin nodeChildren5.length) :
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let cmp := moveComparePorts.trans regs
    let fan := (withHelperPort (intervalOwners 142080)).trans bank
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∃ prep merge : Pr P T Q prime U, ∀ (entry : P) wide band, host entry = recursiveBandDispatch cmp wide band →
      ∀ (p c : CutoffNodeInput), c.node = scheduledChild prime p.node i →
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks T prime)
        (size : c.cells*142080 = p.cells),
      RecordPayload payload (fun _ => blank) 0 x S →
      (∀ j, S.L (bank j) = []) → (∀ j, S.R (bank j) = []) →
      S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
      (∀ j, S.R (count j) = []) → (S.R (r 0)).length = p.w →
      S.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)) →
      S.R (r 2) = (Routines.hdr p.node 4).map bitSymbol →
      (∀ j : Fin 38, 3 ≤ j.val → S.R (r j) = []) →
      (∀ j, j ≠ 3 → j ≠ 4 → S.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol) →
      S.R cut = binSyms c.root.width.size c.cutoff → 0 < c.cells →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      ∀ (effect : (Fin 142081 → Fin c.cells → ZMod 2) → Prop) price,
      (∀ v D, ParentStageWords (fun j => fan (j.castAdd 2)) fan c.cells
          (Fin.lastCases (fun _ => 0) (fun row j => x ((finProdFinEquiv (j,row)).cast size))) D →
        (∀ j, D.R (moveSeedHeaders r fields cut j) = nodeSeedWords c j) →
        ∃ z F n, Exec host (if 49*(c.w+1) ≤ 64*c.cutoff then band else wide) (mk v D) n (mk z F) ∧
          z.user = v.user ∧ CleanupBound D F n price ∧
          ∃ y, ParentStageWords (fun j => dst (j.castAdd 2)) dst c.cells y F ∧ effect y) →
      ∃ z F n, Exec host ((prep.seq (.call entry)).seq merge) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+2000000000*p.cells+12) ∧
        ∃ y, effect y ∧ RecordPayload (bank (moveReturnPorts 0)) (fun _ => blank) 0
          (fun k : Fin (c.cells*142080) => let q := finProdFinEquiv.symm k; y q.2.castSucc q.1) F := by
  intro r cut cmp fan fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadCount payloadOff apart copyPorts capacity
  have cutOff (k : Fin 38) : cut ≠ r k := regs.injective.ne (by intro eq; have := congrArg Fin.val eq; change 38 = k.val at this; omega)
  obtain ⟨headers,prepare⟩ := scheduledMovePayloadHeaders host r fields cut payload tmp count apart
    fieldsOff cutOff (fun k => countOff _) inheritedOff (countOff _).symm i
  obtain ⟨pack,split⟩ := exactSplitEntry host bank tmp buf tmpOff bufOff distinct capacity
  let saved := moveReturnPorts.trans bank
  let ports := returnedMergeBank saved (childReturnFan dst) disjoint
  obtain ⟨merge,finish⟩ := placedChargedMergeReturn host ports capacity
  refine ⟨(headers.seq (loadCompactWord payload tmp (bank (Fin.succ 0)))).seq pack,merge,?_⟩
  intro entry wide band installed p c child x u S size data left free tl tr br empty clock radix middle fresh inherited cutoff pos headersOff effect price branch
  obtain ⟨v,D,a,prep,user,headerCost,words,frame⟩ := prepare p c child u S x data tl tr empty clock radix middle fresh inherited cutoff
  have same j (h : j ≠ count 2) (off : ∀ k, j ≠ regs k) := frame j (by
    intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · exact h eq
    · obtain ⟨k,_,eq⟩ := List.mem_map.mp mem
      exact off _ eq.symm)
  have keep j := same _ (bankCount j) (bankOff j)
  have t := same tmp tmpCount (fun k => (temps k).1)
  have b := same buf bufCount (fun k => (temps k).2)
  let dest := bank (Fin.succ 0)
  let y := fun j => x (Fin.cast size j)
  have src := same payload payloadCount payloadOff
  have reads : WordAtZero y (D.L payload) (D.R payload) := by
    rw [src.1,src.2]
    have original : WordAtZero x (S.L payload) (S.R payload) := by
      intro k
      rw [← encodedOwnerCell]
      simpa only [sub_zero,List.map_ofFn] using data k
    have castWord {a b : ℕ} (h : a = b) (f : Fin b → ZMod 2) (L R) :
        WordAtZero f L R → WordAtZero (fun j => f (Fin.cast h j)) L R := by subst b; exact id
    exact castWord size x _ _ original
  obtain ⟨w,wu,copy⟩ := loadCompactWord_exec host payload tmp dest copyPorts y v D reads
    (t.1.trans tl) (t.2.trans tr)
  rw [(keep _).2.trans (free _),List.append_nil] at copy
  let E := {D with R := Function.update D.R dest (List.ofFn fun j => SparseRoleCircuit.encode (y j))}
  have unchanged j (ne : j ≠ dest) : E.R j = D.R j := Function.update_of_ne ne ..
  obtain ⟨z,F,n,exec,zu,splitCost,rows,_,space,rest⟩ := split pos y w E
    (Function.update_self ..) (fun j => (keep j).1.trans (left j))
    (fun j ne => (unchanged _ (bank.injective.ne ne)).trans ((keep j).2.trans (free j)))
    (t.1.trans tl) ((unchanged _ (tmpOff _).symm).trans (t.2.trans tr))
    ((unchanged _ (bufOff _).symm).trans (b.2.trans br))
  obtain ⟨width,cutAt,clear⟩ := moveCompareHeaders regs fields (count 2) c S D words frame (fun k => countOff _) fresh
  have kept j := ((rest (cmp j) (fun k => bankOff k _)).2).trans (unchanged _ (bankOff _ _).symm)
  rw [size] at splitCost
  norm_num [intervalSplitTapes] at splitCost
  have allHeaders j := ((rest _ (fun k => headersOff k j)).2.trans
    (unchanged _ (headersOff _ j).symm)).trans (words j)
  obtain ⟨last,G,m,dispatch,same,bill,out⟩ := dispatchRecursiveBand host cmp wide band c z F
    ((congrArg List.length (kept 0)).trans width) ((kept 1).trans cutAt)
    (fun j hj => (kept j).trans (clear j hj)) (fun G => ∃ y, ParentStageWords (fun j => dst (j.castAdd 2)) dst c.cells y G ∧ effect y) price (by
      intro v same
      obtain ⟨last,G,m,run,user,paid,out⟩ := branch v F rows allHeaders
      exact ⟨last,G,m,run,user.trans same,paid,out⟩)
  have callCost : CleanupBound F G (m+2) (price+10000*c.cells+2) := by
    intro js nd
    have h := bill js nd
    omega
  obtain ⟨y,returned,action⟩ := out
  have rowsOut := ParentStageWords.returnFan (bank := Function.Embedding.refl (Fin T)) returned
  obtain ⟨w,H,t,ret,finalUser,payloadOut,_,cost⟩ := finish pos (fun row => y row.castSucc) last G
    ((returnedMergeBank_owners saved (childReturnFan dst) disjoint) ▸ rowsOut)
  rw [show ports 0 = saved 0 from returnedMergeBank_target ..] at payloadOut
  refine ⟨w,H,_,((((prep.seq copy).seq exec).seq (Exec.call (installed ▸ dispatch))).seq ret),
    finalUser.trans (same.trans (zu.trans (wu.trans user))),?_,y,action,payloadOut⟩
  apply coverReturnCharge (ports := saved) (bound := 4)
  · intro j
    change cleanupWeight (S.L (bank _)) (S.R (bank _)) ≤ 4
    simp [left,free,cleanupWeight]
  intro js nd covered
  have mergeCost := cost js nd (by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · rw [show ports 0 = saved 0 from returnedMergeBank_target ..]
      exact covered 0
    · rw [show ports (mergeInnerPort 0) = saved 1 from returnedMergeBank_inner saved _ disjoint 0]
      exact covered 1
    · rw [show ports (mergeInnerPort 1) = saved 2 from returnedMergeBank_inner saved _ disjoint 1]
      exact covered 2)
  have childCost := callCost js nd
  have charge := headerCost js nd
  let extra := 4*(301*p.cells+2)+4
  have growth := placedCleanup_cost_le bank D F cleanupWeight 0 ((intervalSplitTapes+1)*extra)
    (fun j off => ⟨(rest j off).1,((rest j off).2).trans (unchanged _ (off _).symm)⟩) (by
      intro is unique
      have each (j : Fin (intervalSplitTapes+1)) (_ : j ∈ is) :
          cleanupWeight (F.L (bank j)) (F.R (bank j)) ≤ extra := by
        have bound := space j
        rw [size] at bound
        dsimp [cleanupWeight,extra]
        omega
      have total := List.sum_le_sum each
      simp only [List.map_const',List.sum_replicate_nat] at total
      have length : is.length ≤ intervalSplitTapes+1 := by simpa using unique.length_le_card
      rw [Nat.zero_add]
      exact (total.trans (Nat.mul_le_mul_right extra length)).trans (Nat.le_add_left ..)) js nd
  dsimp only [intervalSplitTapes,extra,cleanupWeight] at growth
  change _ + tapeCharge cleanupWeight js H ≤ tapeCharge cleanupWeight js S+_
  change t+tapeCharge cleanupWeight js H ≤ tapeCharge cleanupWeight js G+_ at mergeCost
  change m+2+tapeCharge cleanupWeight js G ≤ tapeCharge cleanupWeight js F+_ at childCost
  change a+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+_ at charge
  rw [size] at mergeCost
  norm_num [intervalSplitTapes] at mergeCost
  dsimp only [nodeHeaderSetupRate] at charge
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
