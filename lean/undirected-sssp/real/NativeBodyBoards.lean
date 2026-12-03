import NativeRoles
import BusinessIndex
import SSSP.RawRetirement

/-! Passive closures on independent ticket boards. Filtered boards
retain the global order within a tie, and cross-board retirements
cannot change their physical raw or done banks. -/

namespace UndirectedSSSP.NativeBodyBoards

open scoped NNReal
open RawRetirement

variable {T : Type*} [DecidableEq T]

section Selection

omit [DecidableEq T] in
private theorem minimum_congr {p q : T → Option ℝ≥0} {tickets : List T}
    (eq : ∀ x∈tickets,p x=q x) : minimum p tickets=minimum q tickets := by
  induction tickets with
  | nil => rfl
  | cons t rest ih =>
    simp only [minimum,eq t List.mem_cons_self,ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq T] in
private theorem minimum_none {price : T → Option ℝ≥0} {tickets : List T}
    (empty : ∀ x∈tickets,price x=none) : minimum price tickets=none := by
  induction tickets with
  | nil => rfl
  | cons t rest ih =>
    simp only [minimum,empty t List.mem_cons_self,ih (fun x hx => empty x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq T] in
private theorem minimum_filter (inBoard : T → Bool) (price : T → Option ℝ≥0) (tickets : List T)
    {win : T × ℝ≥0} (got : minimum price tickets=some win) (here : inBoard win.1=true) :
    minimum price (tickets.filter inBoard)=some win := by
  induction tickets generalizing win with
  | nil => contradiction
  | cons x rest ih =>
    cases raw : price x with
    | none =>
      have found : minimum price rest=some win := by rwa [minimum,raw] at got
      rw [List.filter_cons]
      split <;> simp only [minimum,raw,ih found here]
    | some p =>
      cases tail : minimum price rest with
      | none =>
        have same := Option.some.inj (by simpa only [minimum,raw,tail] using got)
        subst win
        have empty := minimum_spec price rest
        rw [tail,MinimumSpec] at empty
        have filtered := minimum_none (fun y present => empty y (List.mem_filter.mp present).1 :
          ∀ y∈rest.filter inBoard,price y=none)
        simp only [List.filter_cons,here,ite_true,minimum,raw,filtered]
      | some yz =>
        obtain ⟨y,z⟩ := yz
        by_cases wins : p≤z
        · have same : (x,p)=win := Option.some.inj (by simpa only [minimum,raw,tail,ite_eq_left wins] using got)
          subst win
          rw [List.filter_cons]
          change inBoard x=true at here
          rw [ite_eq_left here,minimum,raw]
          cases filtered : minimum price (rest.filter inBoard) with
          | none => rfl
          | some uv =>
            obtain ⟨u,v⟩ := uv
            have global := minimum_spec price rest
            have localSpec := minimum_spec price (rest.filter inBoard)
            rw [tail,MinimumSpec] at global
            rw [filtered,MinimumSpec] at localSpec
            have paid := wins.trans (global.2.2 u (List.mem_filter.mp localSpec.1).1 v localSpec.2.1)
            simp only [ite_eq_left paid]
        · have same : (y,z)=win := Option.some.inj (by simpa only [minimum,raw,tail,ite_eq_right wins] using got)
          subst win
          have retained := ih tail here
          rw [List.filter_cons]
          split <;> simp only [minimum,raw,retained,ite_eq_right wins]

end Selection

section Board

variable (inBoard : T → Bool) (rows : T → List (T × ℝ≥0))
variable (admit : T → ℝ≥0 → Prop) [∀ x z, Decidable (admit x z)]

def Agree (one two : Bank T ℝ≥0) : Prop :=
  ∀ x, inBoard x=true → one.raw x=two.raw x ∧ one.done x=two.done x

def Closed : Prop :=
  ∀ x, ∀ next ∈ rows x, inBoard next.1=inBoard x

omit [DecidableEq T] in
private theorem eligible_agree {a b : Bank T ℝ≥0} (same : Agree inBoard a b)
    {x : T} (here : inBoard x=true) : eligible a admit x=eligible b admit x := by
  obtain ⟨raw,done⟩ := same x here
  unfold eligible
  rw [raw,done]

private theorem relax_at {first second : T → Option ℝ≥0} {x : T}
    (same : first x=second x) (z : ℝ≥0) (entries : List (T × ℝ≥0)) :
    relax first z entries x=relax second z entries x := by
  induction entries generalizing first second with
  | nil => exact same
  | cons e rest ih =>
    obtain ⟨v,w⟩ := e
    apply ih
    unfold write
    rw [same]

private theorem relax_other (raw : T → Option ℝ≥0) (z : ℝ≥0) (entries : List (T × ℝ≥0)) (x : T)
    (apart : ∀ e∈entries,e.1≠x) : relax raw z entries x=raw x := by
  induction entries generalizing raw with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨v,w⟩ := e
    rw [relax,ih _ (fun e hit => apart e (List.mem_cons_of_mem _ hit))]
    exact ite_eq_right (Ne.symm (apart _ List.mem_cons_self))

theorem retired_agree {a b : Bank T ℝ≥0} (same : Agree inBoard a b) (v : T) (z : ℝ≥0) :
    Agree inBoard (retire a rows v z) (retire b rows v z) := by
  intro x here
  obtain ⟨raw,done⟩ := same x here
  exact ⟨relax_at raw z (rows v),by simp only [retire,mark,done]⟩

theorem outside_retire (closed : Closed inBoard rows) (a : Bank T ℝ≥0)
    (v : T) (z : ℝ≥0) (outside : inBoard v=false) :
    Agree inBoard (retire a rows v z) a := by
  intro x here
  have apart (e : T × ℝ≥0) (h : e∈rows v) : e.1≠x :=
    fun eq => Bool.noConfusion (here.symm.trans (eq ▸ (closed v e h).trans outside))
  have separate : x≠v := fun eq => Bool.noConfusion (here.symm.trans (eq ▸ outside))
  exact ⟨relax_other _ _ _ _ apart,by simp only [retire,mark,ite_eq_right separate]⟩

private theorem live_decreases (done : T → Option ℝ≥0) (v : T) (z : ℝ≥0) (tickets : List T)
    (live : done v=none) :
    liveCount (mark done v z) tickets ≤ liveCount done tickets ∧
      (v∈tickets → liveCount (mark done v z) tickets<liveCount done tickets) := by
  induction tickets with
  | nil => simp [liveCount]
  | cons x rest ih =>
    by_cases same : x=v
    · subst x
      have applied : mark done v z v=some z := by simp [mark]
      simp only [liveCount,applied,Option.isNone_some,Bool.toNat_false,zero_add,
        live,Option.isNone_none,Bool.toNat_true, List.mem_cons_self,true_implies]
      omega
    · simp only [liveCount,mark,ite_eq_right same,List.mem_cons]
      constructor
      · exact Nat.add_le_add_left ih.1 _
      · intro next
        exact Nat.add_lt_add_left (ih.2 (next.resolve_left (Ne.symm same))) _

private theorem no_live_winner (rows : T → List (T × ℝ≥0)) {bank : Bank T ℝ≥0} {tickets : List T}
    (empty : liveCount bank.done tickets=0) :
    minimum (eligible bank admit) tickets=none := by
  simpa only [run] using run_drains (admit := admit) rows tickets 0 bank empty.le

/-- Running a filtered local board to completion has the exact same
physical raw and retirement banks on that body as running the entire
callback. The local board only needs fuel for its own live tickets. -/
theorem complete_agree (closed : Closed inBoard rows) (tickets : List T)
    (globalFuel localFuel : Nat) (global localBank : Bank T ℝ≥0)
    (state : Agree inBoard global localBank)
    (allFuel : liveCount global.done tickets≤globalFuel)
    (boardFuel : liveCount localBank.done (tickets.filter inBoard)≤localFuel) :
    Agree inBoard (run admit rows tickets globalFuel global)
      (run admit rows (tickets.filter inBoard) localFuel localBank) := by
  have sameMinimum {a b : Bank T ℝ≥0} (same : Agree inBoard a b) :
      minimum (eligible a admit) (tickets.filter inBoard)=minimum (eligible b admit) (tickets.filter inBoard) :=
    minimum_congr (fun x hx => eligible_agree inBoard admit same (List.mem_filter.mp hx).2)
  have emptyLocal {a b : Bank T ℝ≥0} (same : Agree inBoard a b)
      (exhausted : minimum (eligible a admit) tickets=none) :
      minimum (eligible b admit) (tickets.filter inBoard)=none := by
    rw [← sameMinimum same]
    have spec := minimum_spec (eligible a admit) tickets
    rw [exhausted,MinimumSpec] at spec
    apply minimum_none
    exact fun t mem => spec t (List.mem_filter.mp mem).1
  have skip {a : Bank T ℝ≥0} (fuel : Nat)
      (empty : minimum (eligible a admit) (tickets.filter inBoard)=none) :
      run admit rows (tickets.filter inBoard) fuel a=a := by
    cases fuel <;> simp [run,empty]
  induction globalFuel generalizing global localBank localFuel with
  | zero =>
    have exhausted := no_live_winner admit rows (Nat.eq_zero_of_le_zero allFuel)
    rw [run,skip localFuel (emptyLocal state exhausted)]
    exact state
  | succ budget ih =>
    cases hit : minimum (eligible global admit) tickets with
    | none =>
      rw [run,hit,skip localFuel (emptyLocal state hit)]
      exact state
    | some pair =>
      obtain ⟨v,z⟩ := pair
      have spec := minimum_spec (eligible global admit) tickets
      rw [hit,MinimumSpec] at spec
      have more := (live_decreases global.done v z tickets (eligible_some.mp spec.2.1).1).2 spec.1
      have enough : liveCount (retire global rows v z).done tickets≤budget := by
        change liveCount (mark global.done v z) tickets≤budget
        omega
      rw [run,hit]
      cases here : inBoard v with
      | false =>
        have untouched := outside_retire inBoard rows closed global v z here
        exact ih localFuel (retire global rows v z) localBank
          (fun x hx =>
            ⟨(untouched x hx).1.trans (state x hx).1,(untouched x hx).2.trans (state x hx).2⟩)
          enough boardFuel
      | true =>
        have chosen := (sameMinimum state).symm.trans (minimum_filter inBoard _ tickets hit here)
        have localSpec := minimum_spec (eligible localBank admit) (tickets.filter inBoard)
        rw [chosen,MinimumSpec] at localSpec
        have dec := (live_decreases localBank.done v z _ (eligible_some.mp localSpec.2.1).1).2 localSpec.1
        cases localFuel with
        | zero => omega
        | succ localBudget =>
          rw [run,chosen]
          have enoughLocal : liveCount (retire localBank rows v z).done (tickets.filter inBoard)≤localBudget := by
            change liveCount (mark localBank.done v z) _≤localBudget
            omega
          exact ih localBudget (retire global rows v z) (retire localBank rows v z)
            (retired_agree inBoard rows state v z) enough enoughLocal

end Board

open NativeRoles (Address Edges Table operations rawTable tickets)

variable {n m b : Nat}

def bodyTickets (cache : Table n b) (body : Fin b) (x : Address n) : Bool :=
  decide ((cache.get x.site).body=some body)

noncomputable def roster (cache : Table n b) : Vector (List (Address n)) b :=
  BusinessIndex.bucketed (fun x => (cache.get x.site).body) (tickets cache)

theorem roster_at (cache : Table n b) (body : Fin b) :
    (roster cache).get body = (tickets cache).filter (bodyTickets cache body) :=
  BusinessIndex.bucketed_at _ _ _

theorem roster_size (cache : Table n b) (body : Fin b) :
    ((roster cache).get body).length ≤
      7 * ((List.finRange n).filter (fun v => decide ((cache.get v).body=some body))).length := by
  rw [roster_at]
  let roles := fun v : Fin n => (NativeRoles.available (cache.get v).hard).map (fun r => (⟨v,r⟩ : Address n))
  let owned := fun v : Fin n => decide ((cache.get v).body=some body)
  change (((List.finRange n).flatMap roles).filter (bodyTickets cache body)).length ≤
    7 * ((List.finRange n).filter owned).length
  have bound (vs : List (Fin n)) : ((vs.flatMap roles).filter (bodyTickets cache body)).length ≤
      7 * (vs.filter owned).length := by
    induction vs with
    | nil => simp
    | cons x rest ih =>
      simp only [owned] at ih
      by_cases same : (cache.get x).body=some body
      · have cap : (roles x).length≤7 := by
          cases key : (cache.get x).hard <;> simp [roles,NativeRoles.available,key]
        have retained : (roles x).filter (bodyTickets cache body)=roles x := by
          apply List.filter_eq_self.mpr
          intro a ha
          obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
          simp [bodyTickets,same]
        simp only [List.flatMap_cons,List.filter_append,retained,List.length_append,List.filter_cons,
          owned,same,decide_true,ite_true,List.length_cons,Nat.mul_succ]
        omega
      · have absent : (roles x).filter (bodyTickets cache body)=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
          simp [bodyTickets,same]
        simpa only [List.flatMap_cons,List.filter_append,absent,List.nil_append,List.filter_cons,
          owned,same,decide_false,Bool.false_eq_true,ite_false] using ih
  exact bound _

theorem geometry_roster_size {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0)
    (body : Fin (HardeningPipeline.geometry p pos hk d hd G A multiplier scale).bodyCount) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    ((roster (NativeRoles.table g)).get body).length < 14*d := by
  let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
  have size := roster_size (NativeRoles.table g) body
  simp only [NativeRoles.table_read] at size
  have volume := HardeningPipeline.geometry_body_size p pos hk d hd G A multiplier 0 scale body
  change ((List.finRange n).filter (fun v => decide (g.owner.get v=some body))).length < 2*d at volume
  change ((roster (NativeRoles.table g)).get body).length < 14*d
  omega

noncomputable def rawRows (edges : Edges n m) (cache : Table n b) (factor : ℝ≥0) (x : Address n) :=
  (rawTable (operations edges cache factor)).get x.index

theorem raw_closed (edges : Edges n m) (cache : Table n b) (factor : ℝ≥0) (body : Fin b) :
    Closed (bodyTickets cache body) (rawRows edges cache factor) := by
  rintro x ⟨y,w⟩ found
  obtain ⟨op,registered,passive,tail,head,_⟩ := NativeRoles.raw_membership _ x y w |>.mp found
  obtain ⟨j,one,two⟩ := NativeRoles.passive_body cache factor registered passive
  subst x
  subst y
  simp only [bodyTickets,one,two]

/-- Native raw closures only use the tickets of the current soft body.
The arbitrary full roster yields the same exact physical banks there. -/
theorem native_run (edges : Edges n m) (cache : Table n b) (factor : ℝ≥0) (body : Fin b)
    (admit : Address n → ℝ≥0 → Prop) [∀ x z, Decidable (admit x z)]
    (globalFuel localFuel : Nat) (bank : Bank (Address n) ℝ≥0)
    (globalBound : liveCount bank.done (tickets cache)≤globalFuel)
    (bodyBound : liveCount bank.done ((roster cache).get body)≤localFuel) :
    Agree (bodyTickets cache body)
      (run admit (rawRows edges cache factor) (tickets cache) globalFuel bank)
      (run admit (rawRows edges cache factor) ((roster cache).get body) localFuel bank) := by
  rw [roster_at] at bodyBound ⊢
  exact complete_agree _ _ admit (raw_closed edges cache factor body) _ _ _ bank bank
    (fun _ _ => ⟨rfl,rfl⟩) globalBound bodyBound

end UndirectedSSSP.NativeBodyBoards
