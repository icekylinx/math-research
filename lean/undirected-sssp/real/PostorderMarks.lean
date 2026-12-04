import SSSP.TreeMarks
import Mathlib.Data.List.Duplicate
import Mathlib.Data.Finset.Card
import Mathlib.Order.RelClasses

/-! The stored postorder bit controls the connected components in the original
undirected forest. All witness lists below are used only in proofs. -/
namespace UndirectedSSSP.PostorderMarks
open TreeMarks
open Relation

def labels (key : A→V) : Forest A→List V
  | .nil => []
  | .node a c s => key a::(labels key c++labels key s)

def roots (key : A→V) : Forest A→List V
  | .nil => []
  | .node a _ s => key a::roots key s

def linked (v : V) (rs : List V) (x y : V) :=
  (x=v ∧ y∈rs) ∨ (y=v ∧ x∈rs)

def edge (key : A→V) : Forest A→V→V→Prop
  | .nil,_,_ => False
  | .node a c s,x,y => linked (key a) (roots key c) x y ∨ edge key c x y ∨ edge key s x y

theorem labels_map (key : B→V) (f : A→B) (t : Forest A) :
    labels key (t.map f)=labels (key ∘ f) t := by
  induction t <;> simp_all [Forest.map,labels]

theorem roots_map (key : B→V) (f : A→B) (t : Forest A) :
    roots key (t.map f)=roots (key ∘ f) t := by
  induction t <;> simp_all [Forest.map,roots]

theorem edge_map (key : B→V) (f : A→B) (t : Forest A) (x y : V) :
    edge key (t.map f) x y ↔ edge (key ∘ f) t x y := by
  induction t <;> simp_all [Forest.map,edge,roots_map]

def flags : Forest (V×Bool)→List V
  | .nil => []
  | .node (v,b) c s => (if b then [v] else [])++flags c++flags s

theorem flag_count (t : Forest (V×Bool)) : (flags t).length=countMarks t := by
  induction t with
  | nil => rfl
  | node a c s ic is => obtain ⟨v,b⟩ := a; cases b <;> simp [flags,countMarks,ic,is]; omega

def exposedIDs : Forest (V×Bool)→List V
  | .nil => []
  | .node (_,true) _ s => exposedIDs s
  | .node (v,false) c s => v::(exposedIDs c++exposedIDs s)

theorem exposed_length (t : Forest (V×Bool)) : (exposedIDs t).length=exposed t := by
  induction t with
  | nil => rfl
  | node a c s ic is => obtain ⟨v,b⟩ := a; cases b <;> simp [exposedIDs,exposed,ic,is]; omega

structure Parts (V : Type*) where
  ports : List (List V)
  inside : List (List V)

def layout : Forest (V×Bool)→Parts V
  | .nil => ⟨[],[]⟩
  | .node (_,true) c s =>
    ⟨(layout s).ports,(layout c).ports++(layout c).inside++(layout s).inside⟩
  | .node (v,false) c s =>
    ⟨(v::exposedIDs c)::(layout s).ports,(layout c).inside++(layout s).inside⟩

def groups (t : Forest (V×Bool)) := (layout t).ports++(layout t).inside

theorem exposed_ports (t : Forest (V×Bool)) : (layout t).ports.flatten=exposedIDs t := by
  induction t with
  | nil => rfl
  | node a c s ic is => obtain ⟨v,b⟩ := a; cases b <;> simp [layout,exposedIDs,is]

private theorem size_groups (t : Forest (V×Bool)) (small : Small k t) :
    ∀G∈groups t,G.length<k := by
  induction t with
  | nil => simp [groups,layout]
  | node a c s ic is =>
    obtain ⟨v,b⟩ := a
    obtain ⟨root,sc,ss⟩ := small
    specialize ic sc
    specialize is ss
    cases b <;> intro G member
    · simp only [groups,layout,List.mem_append,List.mem_cons] at member
      rcases member with (rfl|h)|h|h
      · have cap := root rfl; simp only [List.length_cons,exposed_length]; omega
      · exact is _ (List.mem_append_left _ h)
      · exact ic _ (List.mem_append_right _ h)
      · exact is _ (List.mem_append_right _ h)
    · simp only [groups,layout,List.mem_append] at member
      rcases member with h|(h|h)|h
      · exact is _ (List.mem_append_left _ h)
      · exact ic _ (List.mem_append_left _ h)
      · exact ic _ (List.mem_append_right _ h)
      · exact is _ (List.mem_append_right _ h)

private theorem count_groups [DecidableEq V] (t : Forest (V×Bool)) (x : V) :
    (layout t).ports.flatten.count x+(layout t).inside.flatten.count x≤(labels Prod.fst t).count x := by
  induction t with
  | nil => simp [layout,labels]
  | node a c s ic is =>
    obtain ⟨v,b⟩ := a
    cases b <;> simp only [layout,labels,List.flatten_append,List.flatten_cons,List.count_append,
      List.count_cons] <;> (try rw [←exposed_ports]) <;> omega

private theorem unique_groups [DecidableEq V] (t : Forest (V×Bool)) (nd : (labels Prod.fst t).Nodup) :
    (groups t).flatten.Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  simpa only [groups,List.flatten_append,List.count_append] using
    (count_groups t x).trans (List.nodup_iff_count_le_one.mp nd x)

private theorem promote (a : V×Bool) (c s : Forest (V×Bool)) {G : List V} (h : G∈groups c) :
    ∃H∈groups (.node a c s),G⊆H := by
  obtain ⟨v,b⟩ := a
  rcases List.mem_append.mp h with port|inner
  · cases b
    · refine ⟨v::exposedIDs c,by simp [groups,layout],?_⟩
      intro x hx; apply List.mem_cons_of_mem; rw [←exposed_ports]
      exact List.mem_flatten.mpr ⟨G,port,hx⟩
    · exact ⟨G,by simp [groups,layout,port],List.Subset.refl _⟩
  · cases b <;> exact ⟨G,by simp [groups,layout,inner],List.Subset.refl _⟩

private theorem keep_right (a : V×Bool) (c s : Forest (V×Bool)) {G : List V} (h : G∈groups s) :
    G∈groups (.node a c s) := by
  obtain ⟨v,b⟩ := a
  rcases List.mem_append.mp h with port|inner <;> cases b <;> simp_all [groups,layout]

private theorem inherited (a : V×Bool) (c s : Forest (V×Bool)) {x : V} (hx : x∉flags (.node a c s)) :
    x∉flags c ∧ x∉flags s := by
  obtain ⟨v,b⟩ := a
  cases b <;> simp [flags] at hx <;> tauto

private theorem root_open (t : Forest (V×Bool)) {x : V} (member : x∈roots Prod.fst t) (clear : x∉flags t) :
    x∈exposedIDs t := by
  induction t with
  | nil => simp [roots] at member
  | node a c s ic is =>
    obtain ⟨v,b⟩ := a
    have down := (inherited (v,b) c s clear).2
    rcases List.mem_cons.mp member with atroot|later
    · change x=v at atroot; subst v
      cases b
      · exact List.mem_cons_self
      · simp [flags] at clear
    · specialize is later down
      cases b <;> simp [exposedIDs,is]

theorem cover (t : Forest (V×Bool)) {x : V} (present : x∈labels Prod.fst t) (clear : x∉flags t) :
    ∃G∈groups t,x∈G := by
  induction t with
  | nil => simp [labels] at present
  | node a c s ic is =>
    obtain ⟨v,b⟩ := a
    have down := inherited (v,b) c s clear
    rcases List.mem_cons.mp present with atroot|rest
    · change x=v at atroot; subst v
      cases b
      · exact ⟨x::exposedIDs c,by simp [groups,layout],List.mem_cons_self⟩
      · simp [flags] at clear
    · rcases List.mem_append.mp rest with left|right
      · obtain ⟨G,mem,within⟩ := ic left down.1
        obtain ⟨H,hit,sub⟩ := promote (v,b) c s mem
        exact ⟨H,hit,sub within⟩
      · obtain ⟨G,mem,within⟩ := is right down.2
        exact ⟨G,keep_right _ _ _ mem,within⟩

theorem edge_group (t : Forest (V×Bool)) {x y : V} (adj : edge Prod.fst t x y)
    (cx : x∉flags t) (cy : y∉flags t) : ∃G∈groups t,x∈G ∧ y∈G := by
  induction t with
  | nil => exact False.elim adj
  | node a c s ic is =>
    obtain ⟨v,b⟩ := a
    have childX := inherited (v,b) c s cx
    have childY := inherited (v,b) c s cy
    rcases adj with direct|left|right
    · rcases direct with ⟨atroot,child⟩|⟨atroot,child⟩
      · change x=v at atroot; subst v
        have e := root_open c child childY.1
        cases b
        · exact ⟨_,by simp [groups,layout],List.mem_cons_self,List.mem_cons_of_mem _ e⟩
        · simp [flags] at cx
      · change y=v at atroot; subst v
        have e := root_open c child childX.1
        cases b
        · exact ⟨_,by simp [groups,layout],List.mem_cons_of_mem _ e,List.mem_cons_self⟩
        · simp [flags] at cy
    · obtain ⟨G,mem,gx,gy⟩ := ic left childX.1 childY.1
      obtain ⟨H,hit,sub⟩ := promote (v,b) c s mem
      exact ⟨H,hit,sub gx,sub gy⟩
    · obtain ⟨G,mem,gx,gy⟩ := is right childX.2 childY.2
      exact ⟨G,keep_right _ _ _ mem,gx,gy⟩

private theorem unique_bracket (gs : List (List V)) (nd : gs.flatten.Nodup) {A B : List V} {x : V}
    (inA : A∈gs) (inB : B∈gs) (a : x∈A) (b : x∈B) : A=B := by
  induction gs with
  | nil => simp at inA
  | cons g rest ih =>
    have h := List.pairwise_append.mp nd
    rcases List.mem_cons.mp inA with rfl|left <;> rcases List.mem_cons.mp inB with rfl|right
    · rfl
    · exact False.elim (h.2.2 _ a _ (List.mem_flatten.mpr ⟨_,right,b⟩) rfl)
    · exact False.elim (h.2.2 _ b _ (List.mem_flatten.mpr ⟨_,left,a⟩) rfl)
    · exact ih h.2.1 left right

/-- Any undirected walk remaining after additional marks are inserted lies
inside a single strict postorder component. -/
theorem component_group [DecidableEq V] (t : Forest (V×Bool))
    (nd : (labels Prod.fst t).Nodup) (extra : V→Prop) (x : V)
    (present : x∈labels Prod.fst t) (clear : x∉flags t) :
    ∃G∈groups t, ∀y,ReflTransGen (fun a b =>
      edge Prod.fst t a b ∧ a∉flags t ∧ b∉flags t ∧ extra a ∧ extra b) x y → y∈G := by
  obtain ⟨G,mem,gx⟩ := cover t present clear
  refine ⟨G,mem,?_⟩
  intro y walk
  induction walk with
  | refl => exact gx
  | tail walk step ih =>
    obtain ⟨H,hit,ha,hb⟩ := edge_group t step.1 step.2.1 step.2.2.1
    have eq := unique_bracket (groups t) (unique_groups t nd) mem hit ih ha
    exact eq ▸ hb

/-- Any undirected walk remaining after additional marks are inserted lies
inside a single strict postorder component. -/
theorem component [DecidableEq V] (t : Forest (V×Bool)) (small : Small k t)
    (nd : (labels Prod.fst t).Nodup) (extra : V→Prop) (x : V)
    (present : x∈labels Prod.fst t) (clear : x∉flags t) :
    ∃G : List V,G.length<k ∧ ∀y,ReflTransGen (fun a b =>
      edge Prod.fst t a b ∧ a∉flags t ∧ b∉flags t ∧ extra a ∧ extra b) x y → y∈G := by
  obtain ⟨G,mem,inside⟩ := component_group t nd extra x present clear
  exact ⟨G,size_groups t small _ mem,inside⟩

end UndirectedSSSP.PostorderMarks
