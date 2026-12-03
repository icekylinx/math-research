import BandSites

/-! Each edge retained by Kruskal has a cut on which it is the only retained
edge. This identifies the handles of the four-pass construction exactly. -/
namespace UndirectedSSSP.ForestCuts
open Kruskal (State Edge)
variable {V W : Type*} [DecidableEq V]

def Partitioned (s : State V W) := ∀ e∈s.kept, s.name e.x=s.name e.y

def Only (es : List (Edge V W)) (e : Edge V W) (side : V → Bool) :=
  side e.x≠side e.y ∧ ∀ f∈es, side f.x≠side f.y → f=e

def Separated (s : State V W) := ∀ e∈s.kept, ∃ side : V → Bool, Only s.kept e side

theorem next (s : State V W) (e : Edge V W) (parts : Partitioned s) (cuts : Separated s) :
    Partitioned (Kruskal.accept s e) ∧ Separated (Kruskal.accept s e) := by
  by_cases same : s.name e.x=s.name e.y
  · simpa [Kruskal.accept,same] using And.intro parts cuts
  simp only [Kruskal.accept,if_neg same]
  constructor
  · simp only [Partitioned,List.mem_cons]
    rintro f (rfl | prev)
    · simp [Kruskal.merge,same]
    · simp only [Kruskal.merge,parts f prev]
  · simp only [Separated,List.mem_cons]
    rintro f (rfl | old)
    · let side := fun v => decide (s.name v=s.name f.y)
      refine ⟨side,by simp [side,same],?_⟩
      intro f mem cross
      rcases List.mem_cons.mp mem with rfl | inOld
      · rfl
      · exact False.elim (cross (by simp [side,parts f inOld]))
    · obtain ⟨side,sep,unique⟩ := cuts f old
      let flip := fun v => s.name v=s.name e.y ∧ side e.x≠side e.y
      let newSide := fun v => if flip v then !side v else side v
      have preserved {x y : V} (cl : s.name x=s.name y) : newSide x=newSide y ↔ side x=side y := by
        simp only [newSide,flip,cl]
        split <;> simp
      have joined : newSide e.x=newSide e.y := by
        simp only [newSide,flip,same,false_and,if_false,true_and]
        cases hx : side e.x <;> cases hy : side e.y <;> simp
      refine ⟨newSide,fun z => sep ((preserved (parts f old)).mp z),?_⟩
      intro q mem cross
      rcases List.mem_cons.mp mem with rfl | inOld
      · exact False.elim (cross joined)
      · exact unique q inOld (fun z => cross ((preserved (parts q inOld)).mpr z))

theorem all [LinearOrder W] (es : List (Edge V W)) {f : Edge V W} (kept : f∈Kruskal.forest es) :
    ∃ cut : V → Bool, Only (Kruskal.forest es) f cut := by
  have loop (s : State V W) (xs : List (Edge V W)) (parts : Partitioned s) (cuts : Separated s) :
      Separated (Kruskal.run s xs) := by
    induction xs generalizing s with
    | nil => exact cuts
    | cons x xs ih =>
      have z := next s x parts cuts
      exact ih _ z.1 z.2
  exact loop Kruskal.empty (Kruskal.ordered es) (by simp [Partitioned,Kruskal.empty]) (by simp [Separated,Kruskal.empty]) _ kept

open TruncatedPrim (Graph Walk)
variable {n m : Nat}

theorem fixed [LinearOrder W] (g : Graph n m W) (ids : List (Fin m))
    (safe : ∀ i∈ids, g.edge i∈Kruskal.forest (TruncatedPrim.input g))
    (covers : ∀ i, Walk g ids (g.edge i).x (g.edge i).y) (e : Fin m) :
    e∈ids ↔ g.edge e∈Kruskal.forest (TruncatedPrim.input g) := by
  refine ⟨safe e,fun inTree => ?_⟩
  obtain ⟨side,cross,only⟩ := all _ inTree
  obtain ⟨u,v,U,Vv,d,mem,tu,hv⟩ := BandSites.crosses (covers e) cross
  have dart : side (TruncatedPrim.tail g d)≠side (TruncatedPrim.head g d) := by rw [tu,hv,U];exact Ne.symm Vv
  have q : side (g.edge d.1).x≠side (g.edge d.1).y := by
    cases orient : d.2 <;> simp [TruncatedPrim.tail,TruncatedPrim.head,orient] at dart
    · exact dart
    · exact Ne.symm dart
  have eq := only _ (safe d.1 mem) q
  exact g.unique (congrArg Kruskal.Edge.cost eq) ▸ mem

theorem prim [LinearOrder W] (g : Graph n m W) (conn : TruncatedPrim.Connected g) (pos : 0<n) :
    (∀ i, i∈(TruncatedPrim.four g conn).kept ↔ g.edge i∈Kruskal.forest (TruncatedPrim.input g)) ∧
    (TruncatedPrim.four g conn).work≤40*(m+n*Accounting.L n) := by
  obtain ⟨safe,cover,work⟩ := TruncatedPrim.four_passes g conn pos
  exact ⟨fixed g _ safe (fun i => cover _ _),work⟩

theorem dictionary_handles (es : OriginalSSSP.Edges n m)
    (conn : TruncatedPrim.Connected (PermanentBands.tagged es)) (pos : 0<n) :
    (TruncatedPrim.four (PermanentBands.tagged es) conn).kept.toFinset=(PermanentBands.handles es).toFinset := by
  ext i
  rw [List.mem_toFinset,List.mem_toFinset,(prim _ conn pos).1]
  constructor
  · intro member
    exact List.mem_map.mpr ⟨_,member,rfl⟩
  · intro member
    obtain ⟨e,kept,name⟩ := List.mem_map.mp member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Kruskal.forest_in_input _ kept)
    subst i
    exact kept

end UndirectedSSSP.ForestCuts
