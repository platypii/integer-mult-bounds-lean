module

public import IntegerMultBounds.MathlibTM2.M6.BitScalarMoveSequence
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopyInterval
public import IntegerMultBounds.MathlibTM2.M6.BitParentControlSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout M8.Machine.Segments
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- Allocate the nine window programs around one helper and run them in source order.
Each window receives its own private seed and the previous window's compact helper. -/
theorem sharedCompactCopyWindows {Q : ℕ} {U : Type} (stage : Fin 9) (run : StageRun) :
    let J := Fin Copy.lifecycles.length
    ∀ (H : J → ℕ) (owners : ∀ j, Fin (142081+2) ↪ Fin (H j)) (P : J → Type)
      (body : ∀ j, P j → Pr (P j) (H j) Q prime U) (window : ∀ j, Pr (P j) (H j) Q prime U),
    ∃ (N : ℕ) (fan : Fin (142081+2) ↪ Fin N) (R : Type) (host : R → Pr R N Q prime U)
      (code : Pr R N Q prime U) (place : ∀ j, Fin (H j) ↪ Fin N),
    (∀ j l, (∀ i, owners j i ≠ l) →
      (∀ i, fan i ≠ place j l) ∧ ∀ m, m ≠ j → ∀ k, place m k ≠ place j l) ∧
    ∀ (seed : ∀ j, Stacks (H j) prime) (ownersIn : Stacks (142081+2) prime),
    ∃ prepared : Stacks N prime, embStk fan prepared = ownersIn ∧
    (∀ j l, (∀ i, owners j i ≠ l) → prepared.R (place j l) = (seed j).R l) ∧
    ∀ w B K (price : J → ℕ),
    let V := (prime^w)^16*(B*prime^(64*(w*64))*K)
    let helper := (Fin.last 142080).castAdd 2
    let X := Fin 142081 → Fin V → ZMod 2
    (∀ j (x : X) u S, HelperFan (owners j) x S →
      (∀ l, (∀ i, owners j i ≠ l) → S.L l = (seed j).L l ∧ S.R l = (seed j).R l) →
      cleanupWeight (S.L (owners j helper)) (S.R (owners j helper)) ≤ 2*V+4 →
      ∃ z F t y, Exec (body j) (window j) (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (price j) ∧ HelperFan (owners j) y F ∧
        cleanupWeight (F.L (owners j helper)) (F.R (owners j helper)) ≤ 2*V+4 ∧
        CopyFanoutEffect stage run.1 run.2 Copy.lifecycles[j.val] (List.getElem_mem ..) w B K x y) →
    ∀ (x : X) u S, HelperFan fan x S →
      (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
      cleanupWeight (S.L (fan helper)) (S.R (fan helper)) ≤ 2*V+4 →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t ((List.ofFn price).sum+1) ∧ HelperFan fan y F ∧
        cleanupWeight (F.L (fan helper)) (F.R (fan helper)) ≤ 2*V+4 ∧
        InvocationComponentEffect stage run w B K 1 x y := by
  intro J H owners P body window
  classical
  obtain ⟨N,fan,bank,atOwner,_,prepare,apart⟩ := copyWindowBanks H owners
  let host := fun g : (j : J) × P j => embProg (bank g.1) (Sigma.mk g.1) (body g.1 g.2)
  let placed := fun j => embProg (bank j) (Sigma.mk j) (window j)
  refine ⟨N,fan,_,host,(List.finRange _).foldr (fun j tail => (placed j).seq tail) (.act .done),bank,apart,?_⟩
  intro seed ownersIn
  obtain ⟨prepared,view,privateSeed⟩ := prepare ownersIn seed
  refine ⟨prepared,view,fun j l off => (privateSeed j l off).2,?_⟩
  intro w B K price V helper X work x u S live fresh compact
  let saved := fun j (E : Stacks N prime) => ∀ l, (∀ i, owners j i ≠ l) →
    E.L (bank j l) = (seed j).L l ∧ E.R (bank j l) = (seed j).R l
  let ready := fun (x : X) (E : Stacks N prime) => HelperFan fan x E ∧
    cleanupWeight (E.L (fan helper)) (E.R (fan helper)) ≤ 2*V+4
  let effect := fun (j : J) => CopyFanoutEffect stage run.1 run.2 Copy.lifecycles[j.val] (List.getElem_mem ..) w B K
  let trace := fun (ls : List J) (x y : X) => ls.foldr (fun i next a =>
    ∃ b, effect i a b ∧ next b) (fun a => a = y) x
  have project j (E : Stacks N prime) : embStk (owners j) (embStk (bank j) E) = embStk fan E := by
    simp only [embStk,Function.comp_def,atOwner]
  have sweep := scheduledWindows_exec true host effect trace (fun _ => rfl)
    (fun _ _ _ y _ e tail => ⟨y,e,tail⟩) ready saved price placed (fun _ => 0) (by
      intro j data v E ok initial
      obtain ⟨q,G,m,y,runW,same,paid,out,stock,act⟩ := work j data (embDn (bank j) v) (embStk (bank j) E)
        (by simpa only [HelperFan,project] using ok.1) initial
        (by simpa only [embStk,Function.comp_apply,atOwner] using ok.2)
      obtain ⟨z,F,exec,_,user,projection,off⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
        (bank j).injective (fun _ => rfl) runW v rfl E rfl
      subst G
      refine ⟨z,F,m,y,exec,CleanupBound.place (bank j) off paid,user.trans same,⟨?_,?_⟩,act,?_⟩
      · simpa only [HelperFan,project] using out
      · simpa only [embStk,Function.comp_apply,atOwner] using stock
      · intro i ne old l outside
        obtain ⟨l₁,r₁⟩ := off _ ((apart i l outside).2 j ne.symm)
        exact ⟨l₁.trans (old l outside).1,r₁.trans (old l outside).2⟩)
    (List.finRange _) (List.nodup_finRange _)
  obtain ⟨z,F,t,y,exec,paid,same,done,steps⟩ := sweep x u S ⟨live,compact⟩ (fun j _ l outside => by
    obtain ⟨l₁,r₁⟩ := fresh _ (apart j l outside).1
    exact ⟨l₁.trans (privateSeed j l outside).1,r₁.trans (privateSeed j l outside).2⟩)
  exact ⟨z,F,t,y,exec,same,by simpa only [List.ofFn_eq_map,Nat.add_zero,workerCost,ite_true] using paid,done.1,done.2,
    copyWindowTrace stage run.1 run.2 x y steps⟩

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
local notation "B" => rowSwapBlock.tapes+35

/-- Run all nine installed in-band COPY windows on the same owner tapes. -/
theorem installedCopySweep {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ),
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let payload := caller source
    let tmp := caller temp
    let buf := caller buffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    rowSwapBlock.states ≤ Q →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    ∀ (stage : Fin 9) (phase : StageRun),
    let J := Fin Copy.lifecycles.length
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (F : Type) (body : F → Pr F G Q prime U)
      (code : Pr F G Q prime U) (setup swaps rate basisRate : J → ℕ) (target : J × Fin 8 ↪ Fin G),
    (∀ i k, fan k ≠ target i) ∧
    ∀ {Z : ℕ} (place : Fin G ↪ Fin Z) (parent : Fin (T+N) ↪ Fin Z) (copyTmp copySaved : Fin Z),
    let dst := target.trans place
    let header := parentMoveHeaders r fields cut
    (∀ i j, dst i ≠ parent (header j)) →
    (∀ i, [parent (header i.2),dst i,copyTmp,copySaved].Nodup) →
    let machine := fun j => embProg place id (body j)
    ∃ codeWithHeaders : Pr F Z Q prime U,
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun j : J => scheduledChild prime p.node (copyChildPosition (stage,phase,j))
      (∀ j, p.cutoff < (child j).width) → 49*(7*(p.w+1)) ≤ 4096*p.cutoff →
      let W := p.stageWidth
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let V := M^16*W
      let bill := fun j : J =>
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (child j)+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+
        rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+basisRate j*V+390+
        39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
      ∀ (parentImage : Stacks (T+N) prime), MoveControls p r fields cut count tmp buf parentImage →
      ∀ shared, ∃ prepared : Stacks G prime, embStk fan prepared = shared ∧
      (∀ i, prepared.R (target i) = parentImage.R (header i.2)) ∧
      let helper := place (fan ((Fin.last 142080).castAdd 2))
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan (fan.trans place) x S →
        embStk parent S = parentImage →
        (∀ i, S.R (dst i) = []) → S.R copyTmp = [] → S.R copySaved = [] →
        (∀ l, (∀ i, fan i ≠ l) → S.L (place l) = prepared.L l ∧
          ((∀ i, target i ≠ l) → S.R (place l) = prepared.R l)) →
        cleanupWeight (S.L helper) (S.R helper) ≤ 2*V+4 →
        ∃ z F n out, Exec machine codeWithHeaders (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n (2700*p.cells+((List.ofFn bill).sum+1)) ∧ HelperFan (fan.trans place) out F ∧
          cleanupWeight (F.L helper) (F.R helper) ≤ 2*V+4 ∧
          InvocationComponentEffect stage phase (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor 1 x out := by
  classical
  obtain ⟨states,build⟩ := installedCopyFanout (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  refine ⟨states,?_⟩
  intro Q enough
  obtain ⟨N,P,D,R,install⟩ := build enough
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  obtain ⟨host,labels,make⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  refine ⟨host,labels,?_⟩
  intro stage phase J
  let place := Fin.castAddEmb 10 (n := T+N)
  let H := (T+N)+10
  let ports := Fin.castAddEmb H (n := B)
  let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
  let share := Record.payloadBank owner (place payload)
  let table := fun j => embProg share id (embProg place id (host j))
  choose A B' L embed owners a b privateBank layout compile using make stage phase
  choose code setup swaps rate basisRate execute using compile
  let ext := fun j : J => Fin.castAddEmb 2 (n := L j)
  let full := fun j => (owners j).trans (ext j)
  let localBody := fun (j : J) i => embProg (ext j) id (embProg (embed j) id (table i))
  obtain ⟨G,fan,F,body,program,windowBank,disjoint,sweep⟩ := sharedCompactCopyWindows stage phase (fun j => L j+2)
    full (fun _ => Label) localBody code
  let header := parentMoveHeaders r fields cut
  let reset := parentMoveReset r fields cut count tmp buf
  have resetMap : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
      (registers 38) counters temp buffer).map caller = reset := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have resetND : reset.Nodup := resetMap ▸ unique.map caller.injective
  let slots : Fin 8 ↪ Fin (T+N) := ⟨header,List.nodup_ofFn.mp (List.nodup_append.mp resetND).1⟩
  let localPort (j : J) := slots.trans (place.trans ((Fin.natAddEmb B).trans ((embed j).trans (ext j))))
  have off (j : J) k i : full j i ≠ localPort j k := by
    apply (ext j).injective.ne
    apply privateBank j
    intro eq
    have val := congrArg Fin.val eq
    change B+(place (header k)).val = 24 at val
    change rowSwapBlock.tapes+35+_ = 24 at val
    omega
  let port := fun i : J × Fin 8 => windowBank i.1 (localPort i.1 i.2)
  have inject : Function.Injective port := by
    rintro ⟨j,k⟩ ⟨m,l⟩ eq
    by_cases h : j = m
    · subst m
      exact congrArg (Prod.mk j) ((localPort j).injective ((windowBank j).injective eq))
    · exact ((disjoint m _ (off m l)).2 j h _ eq).elim
  let target : J × Fin 8 ↪ Fin G := ⟨port,inject⟩
  refine ⟨G,fan,F,body,program,setup,swaps,rate,basisRate,target,fun i => (disjoint i.1 _ (off i.1 i.2)).1,?_⟩
  intro Z arena parentPorts copyTmp copySaved dst parentHeader dstOff copyRegs machine
  obtain ⟨loader,load⟩ := installCopyControlHeaders machine parentPorts r fields cut count tmp buf dst
    copyTmp copySaved dstOff copyRegs
  refine ⟨loader.seq (embProg arena id program),?_⟩
  intro p pos rows label headers child active band W M inst V bill parent parentReady shared
  let valid := fun S : Stacks H prime =>
    MoveControls p r fields cut count tmp buf (embStk place S) ∧
    (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
    (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
    ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
  have separate {n m : ℕ} (j : Fin n) (k : Fin m) : k.natAdd n ≠ j.castAdd m := by
    intro eq
    have e := congrArg Fin.val eq
    change n+k.val = j.val at e
    omega
  obtain ⟨baseSeed,baseReady,clock,offHeader⟩ := parentControlSeed p r fields cut count tmp buf resetND
    (parent.R (r 0)) parentReady.clock
  have headerEq k : baseSeed.R (header k) = parent.R (header k) := by
    fin_cases k
    · exact clock
    · exact baseReady.radix.trans parentReady.radix.symm
    · exact baseReady.middle.trans parentReady.middle.symm
    · exact baseReady.stop.trans parentReady.stop.symm
    · exact (baseReady.inherited 0 (by decide) (by decide)).trans (parentReady.inherited 0 (by decide) (by decide)).symm
    · exact (baseReady.inherited 1 (by decide) (by decide)).trans (parentReady.inherited 1 (by decide) (by decide)).symm
    · exact (baseReady.inherited 2 (by decide) (by decide)).trans (parentReady.inherited 2 (by decide) (by decide)).symm
    · exact (baseReady.inherited 5 (by decide) (by decide)).trans (parentReady.inherited 5 (by decide) (by decide)).symm
  let privateSeed : Stacks H prime :=
    ⟨baseSeed.inp,baseSeed.out,Fin.addCases baseSeed.L (fun _ => []),Fin.addCases baseSeed.R (fun _ => [])⟩
  have baseView : embStk place privateSeed = baseSeed := by
    apply Stacks.ext
    · rfl
    · rfl
    · funext i; simp [embStk,place,privateSeed]
    · funext i; simp [embStk,place,privateSeed]
  have controls : valid privateSeed := by
    refine ⟨baseView ▸ baseReady,?_,?_,fun j => by simp [privateSeed]⟩
    · intro k
      have off (j : Fin 8) : parentMoveHeaders r fields cut j ≠ bank k := by
        fin_cases j <;> first | exact (bankOff k 0).symm | exact (bankOff k 1).symm |
          exact (bankOff k 2).symm | exact (bankOff k 38).symm | exact (headers k 1).symm |
          exact (headers k 2).symm | exact (headers k 3).symm | exact (headers k 6).symm
      simpa only [privateSeed,place,Fin.castAddEmb_apply,Fin.addCases_left] using offHeader (bank k) off
    · intro k
      have off (j : Fin 8) : parentMoveHeaders r fields cut j ≠ k.natAdd T := by
        fin_cases j <;> exact (separate _ k).symm
      simpa only [privateSeed,place,Fin.castAddEmb_apply,Fin.addCases_left] using offHeader (k.natAdd T) off
  let record := binSyms (A := prime) p.root.width.size p.cutoff
  let X := moveRecordSeed p.w W record [] []
  let workerSeed : Stacks (B+H) prime :=
    ⟨privateSeed.inp,privateSeed.out,Fin.addCases X.L privateSeed.L,Fin.addCases X.R privateSeed.R⟩
  have old := moveRecordStacks (w := p.w) (W := W) record (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  have onRecord k : workerSeed.L (ports k) = X.L k ∧ workerSeed.R (ports k) = X.R k := by
    simp [workerSeed,ports]
  have stored := old.1.returnPayload (outBank := scheduledRecordPorts ports) (F := workerSeed)
    (output := fun _ => 0) (fun i _ => onRecord _) (fun z => by
      change _ = readAt blank (workerSeed.L (ports owner)) (workerSeed.R (ports owner)) _
      rw [(onRecord owner).1,(onRecord owner).2]
      exact (old.1.src z).symm)
  have free k (hk : 35 ≤ k.val) := And.intro ((onRecord k).1.trans (old.2 k hk).1)
    ((onRecord k).2.trans (old.2 k hk).2)
  have agree k (ne : k ≠ place payload) :
      (embStk share workerSeed).L k = privateSeed.L k ∧ (embStk share workerSeed).R k = privateSeed.R k := by
    simp only [embStk,Function.comp_apply,share,Record.payloadBank_private _ _ _ ne,workerSeed,Fin.addCases_right]
    trivial
  have ctrl : valid (embStk share workerSeed) := by
    refine ⟨controls.1.restore (fun k hk => agree _ (place.injective.ne ?_)),?_,?_,?_⟩
    · rintro rfl
      change payload ∈ reset at hk
      rw [← resetMap] at hk
      obtain ⟨i,hi,e⟩ := List.mem_map.mp hk
      exact sourceOff (caller.injective e ▸ hi)
    · intro j
      obtain ⟨l,r⟩ := agree _ (place.injective.ne (payloadBank j).symm)
      exact ⟨l.trans (controls.2.1 j).1,r.trans (controls.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := agree _ (place.injective.ne (separate source j))
      exact ⟨l.trans (controls.2.2.1 j).1,r.trans (controls.2.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := agree _ (separate payload j)
      exact ⟨l.trans (controls.2.2.2 j).1,r.trans (controls.2.2.2 j).2⟩
  choose localSeed seeds using fun j : J => layout j (p.w+1) W workerSeed
  obtain ⟨prepared,view,privateView,windows⟩ := sweep localSeed shared
  have contents : ∀ i, prepared.R (target i) = parent.R (header i.2) := by
    rintro ⟨j,k⟩
    have h := congrArg (fun S : Stacks (B+H) prime => S.R ((place (header k)).natAdd B)) (seeds j).1
    apply (privateView j _ (off j k)).trans
    apply h.trans
    simpa only [workerSeed,privateSeed,place,Fin.castAddEmb_apply,Fin.addCases_left,Fin.addCases_right] using headerEq k
  have runWindows := windows (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor bill (by
    intro j x u S live frame compact
    obtain ⟨workerView,pre,post,empty⟩ := seeds j
    obtain ⟨z,F,n,y,exec,user,paid,out,stock,_,effect⟩ := execute j p pos rows label headers (active j) band
      record (fun _ => blank) 0 (fun _ => 0) x u S (localSeed j) empty (workerView ▸ stored) (workerView ▸ free) (workerView ▸ ctrl) pre post live frame compact
    exact ⟨z,F,n,y,exec,user,paid,out,stock.le,effect⟩)
  refine ⟨prepared,view,contents,?_⟩
  intro helper x u S live image vacant ht hs partialSeed compact
  obtain ⟨v,D,m,exec,same,paid,left,written,unchanged⟩ := load p u S (image ▸ parentReady) vacant ht hs
  have fanOff h i : dst i ≠ arena (fan h) := arena.injective.ne ((disjoint i.1 _ (off i.1 i.2)).1 h).symm
  have fanView : HelperFan fan x (embStk arena D) := by
    intro h z
    have original := live h z
    simpa only [embStk,Function.comp_apply,Function.Embedding.trans_apply,left,unchanged _ (fanOff h)] using original
  have privateView l (outside : ∀ i, fan i ≠ l) :
      D.L (arena l) = prepared.L l ∧ D.R (arena l) = prepared.R l := by
    refine ⟨left ▸ (partialSeed l outside).1,?_⟩
    by_cases isHeader : ∃ i, target i = l
    · obtain ⟨i,rfl⟩ := isHeader
      exact (written i).trans ((congrArg (fun X : Stacks (T+N) prime => X.R (header i.2)) image).trans (contents i).symm)
    · have miss i := fun eq => isHeader ⟨i,eq⟩
      exact (unchanged _ (fun i => arena.injective.ne (miss i))).trans ((partialSeed l outside).2 miss)
  obtain ⟨q,E,t,y,run,user,cost,out,stock,effect⟩ := runWindows x (embDn arena v) (embStk arena D) fanView privateView (by
    change cleanupWeight (D.L helper) (D.R helper) ≤ _
    rw [left,unchanged _ (fanOff _)]
    exact compact)
  obtain ⟨z,F,placed,_,zu,projection,frame⟩ := exec_emb (body' := machine) (ι := id) arena.injective
    (fun _ => rfl) run v rfl D rfl
  subst E
  exact ⟨z,F,_,y,exec.seq placed,zu.trans (user.trans same),paid.seq (CleanupBound.place arena frame cost),out,stock,effect⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
