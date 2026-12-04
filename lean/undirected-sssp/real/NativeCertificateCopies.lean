import NativeCertificateGaps
import BusinessIndex

/-! Expand one shared certificate traversal into stable buckets of
physical copies. Original endpoints remain available as inert anchors;
all visits are to the emitted copies. The added routes have zero
horizontal and vertical cost, so multiplicity does not enlarge the
certificate walk or its internal gap budget. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCertificateCopies
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCertificateTrace (Trace stationary)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open NativeCertificateGaps (Gap)
open NativeMergeHierarchy (Tree)
open OriginalOutput (Graph)
variable {A V I J W : Type*} {n : Nat} {G : Graph V ℝ≥0 J}
    {points : Anchors (Fin n) V}

def project (origin : A→Fin n) : Sum (Fin n) A→Fin n
  | .inl x => x
  | .inr a => origin a

def anchors (origin : A→Fin n) (points : Anchors (Fin n) V) : Anchors (Sum (Fin n) A) V :=
  ⟨points.site ∘ project origin,points.offset ∘ project origin⟩

def route (origin : A→Fin n) {a b : Sum (Fin n) A}
    (path : Leg G points (project origin a) (project origin b)) : Leg G (anchors origin points) a b :=
  ⟨path.horizontal,path.path,path.vertical,path.shift⟩

@[simp] theorem route_cost (origin : A→Fin n) {a b : Sum (Fin n) A}
    (path : Leg G points (project origin a) (project origin b)) : (route origin path).cost=path.cost := rfl

def coincident (origin : A→Fin n) {a b : Sum (Fin n) A} (same : project origin a=project origin b) :
    Leg G (anchors origin points) a b where
  horizontal := 0
  path := by
    change NativeClockGaps.Route G (points.site (project origin a)) (points.site (project origin b)) 0
    rw [←same]
    exact .point _
  vertical := 0
  shift := by
    change |points.offset (project origin b)-points.offset (project origin a)|≤(0:ℝ)
    rw [←same]
    simp

@[simp] theorem coincident_cost (origin : A→Fin n) {a b : Sum (Fin n) A}
    (same : project origin a=project origin b) : (coincident (G:=G) (points:=points) origin same).cost=0 := by
  simp only [coincident,Leg.cost,NNReal.coe_zero,add_zero]

def loop (origin : A→Fin n) (u : Fin n) :
    (xs : List A)→(∀a∈xs,origin a=u)→Trace G (anchors origin points) (.inl u) (.inl u)
  | [],_ => .finish (stationary _)
  | a::xs,here =>
    .visit (coincident origin (b:=Sum.inr a) (here a List.mem_cons_self).symm)
      (Trace.prepend (coincident origin (a:=Sum.inr a) (b:=Sum.inl u) (here a List.mem_cons_self))
        (loop origin u xs (fun b hb => here b (List.mem_cons_of_mem _ hb))))

@[simp] theorem loop_visits (origin : A→Fin n) (u : Fin n) (xs : List A) (here : ∀a∈xs,origin a=u) :
    (loop (G:=G) (points:=points) origin u xs here).visits=xs.map Sum.inr := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [loop,Trace.visits,Trace.prepend_visits,ih,List.map_cons]

@[simp] theorem loop_cost (origin : A→Fin n) (u : Fin n) (xs : List A) (here : ∀a∈xs,origin a=u) :
    (loop (G:=G) (points:=points) origin u xs here).cost=0 := by
  induction xs with
  | nil => exact NativeCertificateTrace.stationary_cost _
  | cons a xs ih => simp only [loop,Trace.cost,Trace.prepend_cost,ih,coincident,Leg.cost,NNReal.coe_zero,add_zero]

def expand (origin : A→Fin n) (buckets : Fin n→List A)
    (here : ∀u a,a∈buckets u→ origin a=u) :
    {a b : Fin n}→Trace G points a b→Trace G (anchors origin points) (.inl a) (.inl b)
  | _,_,.finish path => .finish (route origin path)
  | _,_,@Trace.visit _ _ _ _ _ _ u _ path rest =>
    Trace.prepend (route origin (b:=Sum.inl u) path)
      ((loop origin u (buckets u) (here u)).append (expand origin buckets here rest))

@[simp] theorem expand_visits (origin : A→Fin n) (buckets : Fin n→List A)
    (here : ∀u a,a∈buckets u→ origin a=u) {a b : Fin n} (path : Trace G points a b) :
    (expand origin buckets here path).visits=(path.visits.flatMap buckets).map Sum.inr := by
  induction path with
  | finish => rfl
  | visit path rest ih =>
    simp only [expand,Trace.prepend_visits,Trace.append_visits,loop_visits,ih,
      Trace.visits,List.flatMap_cons,List.map_append]

@[simp] theorem expand_cost (origin : A→Fin n) (buckets : Fin n→List A)
    (here : ∀u a,a∈buckets u→ origin a=u) {a b : Fin n} (path : Trace G points a b) :
    (expand origin buckets here path).cost=path.cost := by
  induction path with
  | finish => rfl
  | visit path rest ih =>
    simp only [expand,Trace.prepend_cost,Trace.append_cost,loop_cost,ih,zero_add,Trace.cost]
    rfl

def buckets (origin : A→Fin n) (xs : List A) := BusinessIndex.bucketed (fun a => some (origin a)) xs

theorem in_bucket (origin : A→Fin n) (xs : List A) (u : Fin n) (a : A) :
    a∈(buckets origin xs).get u ↔ a∈xs ∧ origin a=u := by
  simp [buckets,BusinessIndex.bucketed_at]

def roster (origin : A→Fin n) (xs : List A) (order : List (Fin n)) : List A :=
  let table := buckets origin xs
  order.flatMap table.get

theorem roster_mem (origin : A→Fin n) (xs : List A) (order : List (Fin n)) (a : A) :
    a∈roster origin xs order ↔ a∈xs ∧ origin a∈order := by
  simp only [roster,List.mem_flatMap,in_bucket]
  constructor
  · rintro ⟨u,atU,present,same⟩
    exact ⟨present,same ▸ atU⟩
  · rintro ⟨present,atU⟩
    exact ⟨origin a,atU,present,rfl⟩

def walk (origin : A→Fin n) (xs : List A) {a b : Fin n} (path : Trace G points a b) :=
  let table := buckets origin xs
  expand origin table.get (fun u a ha => ((in_bucket origin xs u a).mp ha).2) path

theorem visits (origin : A→Fin n) (xs : List A) {a b : Fin n} (path : Trace G points a b) :
    (walk origin xs path).visits=(roster origin xs path.visits).map Sum.inr := expand_visits ..

theorem cost (origin : A→Fin n) (xs : List A) {a b : Fin n} (path : Trace G points a b) :
    (walk origin xs path).cost=path.cost := expand_cost ..

theorem gaps (origin : A→Fin n) (xs : List A) {a b : Fin n} (path : Trace G points a b) :
    let out := NativeCertificateGaps.Walk.internal (walk origin xs path)
    out.map Gap.ends=((roster origin xs path.visits).map Sum.inr).zip ((roster origin xs path.visits).map Sum.inr).tail ∧
      (out.map (fun edge => edge.leg.cost)).sum≤path.cost := by
  exact ⟨(NativeCertificateGaps.Walk.ends _).trans (congrArg (fun names : List (Sum (Fin n) A) => names.zip names.tail)
    (visits origin xs path)),(NativeCertificateGaps.Walk.cost _).trans_eq (cost origin xs path)⟩

variable {t : Tree n I W}

theorem local_budget (origin : A→Fin n) (xs : List A) (u : Node t) (cert : Certificate G points t)
    (joined : t.Joined) (root : Fin n) (present : root∈t.leaves) (take : Fin n→Bool) :
    let tour := NativeCertificateGaps.tour u cert joined root present take
    let out := NativeCertificateGaps.Walk.internal (walk origin xs tour)
    (out.map (fun edge => edge.leg.cost)).sum≤2*(u.certificate cert).mass :=
  (gaps origin xs _).2.trans_eq (NativeCertificateGaps.tour_cost u cert joined root present take)

end UndirectedSSSP.NativeCertificateCopies
