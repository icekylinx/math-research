import NativeSoftBodyGrowingDelivery

/-! Slabs for prices surviving a physical root. The final slab retains
items whose original root has no strict successor in the agenda. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyReplayCalendar
open NativeDonorBank (set read_set)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyGrowingDelivery (note noted)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

abbrev Receipt (n : Nat) := Fin n × ℝ

structure Calendar (n r : Nat) where
  slabs : Vector (List (Receipt n)) (r+1)
  cursor : Nat
  placed : Nat
  inspected : Nat

def blank (n r : Nat) : Calendar n r :=
  ⟨Vector.replicate (r+1) [],0,0,0⟩

def stock (c : Calendar n r) : Nat := ∑i,(c.slabs.get i).length

def destination (cur : Fin r) (home : Nat) : Fin (r+1) :=
  ⟨min (max cur.val home+1) r,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem later (cur : Fin r) (home : Nat) (before : (destination cur home).val<r) :
    cur.val<(destination cur home).val ∧ home<(destination cur home).val := by
  change min (max cur.val home+1) r<r at before
  change cur.val<min (max cur.val home+1) r ∧ home<min (max cur.val home+1) r
  omega

def place (home : Fin n→Nat) (cur : Fin r) (c : Calendar n r) (z : Receipt n) : Calendar n r :=
  let i := destination cur (home z.1)
  {c with slabs:=set c.slabs i (z::c.slabs.get i),placed:=c.placed+1}

def Earlier (home : Fin n→Nat) (c : Calendar n r) : Prop :=
  ∀i : Fin (r+1),i.val<r → ∀z∈c.slabs.get i,home z.1<i.val

theorem initial (home : Fin n→Nat) : Earlier home (blank n r) := by
  intro i h z hz
  simp [blank,Vector.get] at hz

private theorem replace (table : Vector (List (Receipt n)) (r+1)) (j : Fin (r+1))
    (xs : List (Receipt n)) :
    (∑k,((set table j xs).get k).length)+(table.get j).length=(∑k,(table.get k).length)+xs.length := by
  let F := fun k => ((set table j xs).get k).length
  let G := fun k => (table.get k).length
  have eq : ∑ k∈Finset.univ.erase j,F k=∑ k∈Finset.univ.erase j,G k :=
    Finset.sum_congr rfl (fun k mem => by simp [F,G,read_set,(Finset.mem_erase.mp mem).1])
  have a := Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ j)
  have b := Finset.sum_erase_add (s:=Finset.univ) G (Finset.mem_univ j)
  have hit : F j=xs.length := by simp [F,read_set]
  change (∑k,F k)+G j=(∑k,G k)+xs.length
  omega

theorem placed (home : Fin n→Nat) (cur : Fin r) (c : Calendar n r) (ok : Earlier home c) (z : Receipt n) :
    Earlier home (place home cur c z) ∧ stock (place home cur c z)=stock c+1 ∧
      z∈(place home cur c z).slabs.get (destination cur (home z.1)) := by
  let i := destination cur (home z.1)
  have size := replace c.slabs i (z::c.slabs.get i)
  refine ⟨?_,?_,?_⟩
  · intro k hk u hu
    change u∈(set c.slabs i (z::c.slabs.get i)).get k at hu
    rw [read_set] at hu
    by_cases same : k=i
    · subst k
      simp only [ite_true,List.mem_cons] at hu
      rcases hu with eq | old
      · rw [eq]
        exact (later cur (home z.1) hk).2
      · exact ok i hk u old
    · exact ok k hk u (by simpa [same] using hu)
  · change (∑k,((set c.slabs i (z::c.slabs.get i)).get k).length)=(∑k,(c.slabs.get k).length)+1
    simp only [List.length_cons] at size
    omega
  · simp [place,read_set]

def post (owner : Fin n→Option (Fin b)) (xs : List (Receipt n)) (s : Carry n b) : Carry n b :=
  xs.foldl (fun st z => note owner st z.1) s

theorem posted {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
    (home : Fin n→Nat) (degree : T→Nat) (book : Book A T) (s : Carry n b)
    (ok : Valid addr owner home degree book s) (xs : List (Receipt n)) :
    let final := post owner xs s
    Valid addr owner home degree book final ∧ final.arrivals=s.arrivals+xs.length ∧
      ∀x j,x∈final.inbox.pending.get j ↔ x∈s.inbox.pending.get j ∨
        (owner x=some j ∧ ∃z∈xs,z.1=x) := by
  induction xs generalizing s with
  | nil => simp [post,ok]
  | cons z xs ih =>
    let next := note owner s z.1
    obtain ⟨valid,arrived,pending⟩ := ih next (noted owner addr home degree book s ok z.1)
    obtain ⟨_,inserted⟩ := NativeSoftBodyPending.offered owner s.inbox ok.base.2.1 z.1
    change Valid _ _ _ _ _ (post owner xs next) ∧ _ ∧ _
    refine ⟨valid,?_,?_⟩
    · change (post owner xs next).arrivals=s.arrivals+(z::xs).length
      rw [arrived]
      change s.arrivals+1+xs.length=s.arrivals+(xs.length+1)
      omega
    · intro x j
      change x∈(post owner xs next).inbox.pending.get j ↔ _
      rw [pending]
      change (((x∈(NativeSoftBodyPending.offer owner s.inbox z.1).pending.get j) ∨ _) ↔ _)
      rw [inserted]
      constructor
      · rintro ((⟨eq,belongs⟩ | old) | ⟨belongs,z',listed,at_⟩)
        · subst x
          exact .inr ⟨belongs,z,by simp,rfl⟩
        · exact .inl old
        · exact .inr ⟨belongs,z',List.mem_cons_of_mem z listed,at_⟩
      · rintro (old | ⟨belongs,z',listed,at_⟩)
        · exact .inl (.inr old)
        · rcases List.mem_cons.mp listed with eq | tail
          · subst z'
            exact .inl (.inl ⟨at_.symm,by simpa only [at_] using belongs⟩)
          · exact .inr ⟨belongs,z',tail,at_⟩

structure State (n b r : Nat) where
  raw : Carry n b
  calendar : Calendar n r

def tick (owner : Fin n→Option (Fin b)) (s : State n b r) : State n b r :=
  let c := s.calendar
  if valid : c.cursor<r then
    let i : Fin (r+1) := ⟨c.cursor,by omega⟩
    let next := post owner (c.slabs.get i) s.raw
    ⟨next,{c with slabs:=set c.slabs i [],cursor:=c.cursor+1,inspected:=c.inspected+1}⟩
  else s

structure TickFacts {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
    (home : Fin n→Nat) (degree : T→Nat) (book : Book A T) (s t : State n b r) : Prop where
  valid : Valid addr owner home degree book t.raw
  earlier : Earlier home t.calendar
  mass : t.raw.arrivals+stock t.calendar=s.raw.arrivals+stock s.calendar
  reads : t.calendar.inspected+s.calendar.cursor=s.calendar.inspected+t.calendar.cursor
  cursor : s.calendar.cursor≤t.calendar.cursor
  inserted : t.calendar.placed=s.calendar.placed
  arrivals : s.raw.arrivals≤t.raw.arrivals

theorem ticked {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
    (home : Fin n→Nat) (degree : T→Nat) (book : Book A T) (s : State n b r)
    (ok : Valid addr owner home degree book s.raw) (early : Earlier home s.calendar) :
    TickFacts addr owner home degree book s (tick owner s) := by
  by_cases room : s.calendar.cursor<r
  · let i : Fin (r+1) := ⟨s.calendar.cursor,by omega⟩
    have h := posted addr owner home degree book s.raw ok (s.calendar.slabs.get i)
    have size := replace s.calendar.slabs i []
    simp only [List.length_nil,Nat.add_zero] at size
    simp only [tick,room,↓reduceDIte]
    refine ⟨h.1,?_,?_,by change (s.calendar.inspected+1)+s.calendar.cursor=s.calendar.inspected+(s.calendar.cursor+1);omega,Nat.le_succ _,rfl,?_⟩
    · intro k hk z hz
      change z∈(set s.calendar.slabs i []).get k at hz
      by_cases eq : k=i
      · simp [read_set,eq] at hz
      · exact early k hk z (by simpa [read_set,eq] using hz)
    · change (post owner (s.calendar.slabs.get i) s.raw).arrivals+(∑k,((set s.calendar.slabs i []).get k).length)=
        s.raw.arrivals+(∑k,(s.calendar.slabs.get k).length)
      have paid := h.2.1
      omega
    · change s.raw.arrivals≤(post owner (s.calendar.slabs.get i) s.raw).arrivals
      rw [h.2.1]
      omega
  · simpa only [tick,room,↓reduceDIte] using
      (show TickFacts addr owner home degree book s s from ⟨ok,early,rfl,rfl,le_rfl,rfl,le_rfl⟩)

def walk (owner : Fin n→Option (Fin b)) : Nat→State n b r→State n b r
  | 0,s => s
  | fuel+1,s => walk owner fuel (tick owner s)

theorem walked {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
    (home : Fin n→Nat) (degree : T→Nat) (book : Book A T) (fuel : Nat) (s : State n b r)
    (ok : Valid addr owner home degree book s.raw) (early : Earlier home s.calendar) :
    TickFacts addr owner home degree book s (walk owner fuel s) := by
  induction fuel generalizing s with
  | zero => exact ⟨ok,early,rfl,rfl,le_rfl,rfl,le_rfl⟩
  | succ fuel ih =>
    have first := ticked addr owner home degree book s ok early
    have rest := ih (tick owner s) first.valid first.earlier
    refine ⟨rest.valid,rest.earlier,rest.mass.trans first.mass,?_,first.cursor.trans rest.cursor,rest.inserted.trans first.inserted,first.arrivals.trans rest.arrivals⟩
    have h₁ := first.reads
    have h₂ := rest.reads
    change (walk owner fuel (tick owner s)).calendar.inspected+s.calendar.cursor=
      s.calendar.inspected+(walk owner fuel (tick owner s)).calendar.cursor
    omega

theorem bounded (owner : Fin n→Option (Fin b)) (fuel : Nat) (s : State n b r)
    (ok : s.calendar.cursor≤r) : (walk owner fuel s).calendar.cursor≤r := by
  induction fuel generalizing s with
  | zero => exact ok
  | succ fuel ih =>
    apply ih
    by_cases room : s.calendar.cursor<r
    · simpa only [tick,room,↓reduceDIte] using Nat.succ_le_of_lt room
    · simpa only [tick,room,↓reduceDIte] using ok

theorem cursor_after (owner : Fin n→Option (Fin b)) (fuel : Nat) (s : State n b r)
    (inside : s.calendar.cursor+fuel≤r) : (walk owner fuel s).calendar.cursor=s.calendar.cursor+fuel := by
  induction fuel generalizing s with
  | zero => simp [walk]
  | succ fuel ih =>
    have hit : s.calendar.cursor<r := by omega
    have step : (tick owner s).calendar.cursor=s.calendar.cursor+1 := by simp [tick,hit]
    rw [walk,ih (tick owner s) (by rw [step];omega),step]
    omega

def advance (owner : Fin n→Option (Fin b)) (s : State n b r) (cur : Fin r) :=
  walk owner (cur.val+1-s.calendar.cursor) s

end UndirectedSSSP.NativeSoftBodyReplayCalendar
