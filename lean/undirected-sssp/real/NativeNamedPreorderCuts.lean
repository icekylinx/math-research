import NativeNamedCuts
import AutomaticMarkedMST
import NativePlanningRoutes

/-! Each retained physical tree edge determines precisely the descendant
subtree at its child. This subtree is an interval in the emitted DFS order.
The cut at the lowest common ancestor is the intersection of the two endpoint
cuts, which permits per-edge charging of actual LCA distance queries. -/
noncomputable section
namespace UndirectedSSSP.NativeNamedPreorderCuts
open MSTTreeBuilder (Named Good)
open EulerAncestors (Anc Proper Lowest)
open AutomaticMarkedMST (vertices)
open TruncatedPrim (Graph Dart)
open ReferenceOwnerSeparation (Fundamental)
variable {n m : Nat} {W : Type*} {g : Graph n m W} {ids : List (Fin m)}

structure Cut (n m : Nat) where
  id : Fin m
  tip : Fin n
  below : Finset (Fin n)
  deriving DecidableEq

def cuts : Named n m→List (Cut n m)
  | .vertex _ => []
  | .join l d r => ⟨d.1,r.root,r.sites⟩::(cuts l++cuts r)

theorem ids_at (t : Named n m) : (cuts t).map Cut.id=t.ids := by induction t <;> simp_all [cuts,Named.ids]

theorem ancestry {t : Named n m} (ok : Proper t) {c : Cut n m} (known : c∈cuts t) :
    c.below⊆t.sites ∧ c.tip∈c.below ∧ t.root∉c.below ∧ ∀x,x∈c.below ↔ Anc t c.tip x := by
  induction ok with
  | leaf => contradiction
  | @join l r d gl gr sep il ir =>
    have apart := Finset.disjoint_left.mp sep
    rcases List.mem_cons.mp known with rfl|old
    · refine ⟨Finset.subset_union_right,MSTTreeBuilder.root_mem _,apart (MSTTreeBuilder.root_mem l),fun x => ⟨fun h => .inr (.inl (EulerAncestors.all_below h)),?_⟩⟩
      intro h
      rcases h with hl|hr|⟨eq,hit⟩
      · exact False.elim (apart (EulerAncestors.supports hl).1 (MSTTreeBuilder.root_mem r))
      · exact (EulerAncestors.supports hr).2
      · exact hit
    · rcases List.mem_append.mp old with left|right
      · obtain ⟨sub,tip,away,atL⟩ := il left
        refine ⟨sub.trans Finset.subset_union_left,tip,away,fun x => ⟨fun h => .inl ((atL x).mp h),?_⟩⟩
        intro h
        rcases h with hl|hr|⟨eq,z⟩
        · exact (atL x).mpr hl
        · exact False.elim (apart (sub tip) (EulerAncestors.supports hr).1)
        · exact False.elim (away (eq ▸ tip))
      · obtain ⟨sub,tip,away,atR⟩ := ir right
        have no : l.root∉c.below := fun hx => apart (MSTTreeBuilder.root_mem l) (sub hx)
        refine ⟨sub.trans Finset.subset_union_right,tip,no,fun x => ⟨fun h => .inr (.inl ((atR x).mp h)),?_⟩⟩
        intro h
        rcases h with hl|hr|⟨eq,z⟩
        · exact False.elim (apart (EulerAncestors.supports hl).1 (sub tip))
        · exact (atR x).mpr hr
        · exact False.elim (no (eq ▸ tip))

theorem downward {t : Named n m} (ok : Proper t) {c : Cut n m} (known : c∈cuts t) {u x : Fin n}
    (above : Anc t u x) (inside : u∈c.below) : x∈c.below := by
  induction ok with
  | leaf => contradiction
  | @join l r d gl gr sep il ir =>
    have apart := Finset.disjoint_left.mp sep
    rcases List.mem_cons.mp known with rfl|old
    · rcases above with hl|hr|⟨rfl,z⟩
      · exact False.elim (apart (EulerAncestors.supports hl).1 inside)
      · exact (EulerAncestors.supports hr).2
      · exact z
    · rcases List.mem_append.mp old with hl|hr
      · have prop := ancestry gl hl
        rcases above with a|b|⟨rfl,z⟩
        · exact il hl a
        · exact False.elim (apart (prop.1 inside) (EulerAncestors.supports b).1)
        · exact False.elim (prop.2.2.1 inside)
      · have prop := ancestry gr hr
        rcases above with a|b|⟨rfl,z⟩
        · exact False.elim (apart (EulerAncestors.supports a).1 (prop.1 inside))
        · exact ir hr b
        · exact False.elim (apart (MSTTreeBuilder.root_mem l) (prop.1 inside))

theorem intersection {t : Named n m} (ok : Proper t) {c : Cut n m} (member : c∈cuts t)
    {z x y} (lowest : Lowest t z x y) : z∈c.below ↔ x∈c.below ∧ y∈c.below := by
  let covers := (ancestry ok member).2.2.2
  exact ⟨fun hz => ⟨downward ok member lowest.1 hz,downward ok member lowest.2.1 hz⟩,
    fun ⟨hx,hy⟩ => (covers z).mpr (lowest.2.2 _ ((covers x).mp hx) ((covers y).mp hy))⟩

def Interval (side : Finset (Fin n)) (ls : List (Fin n)) := ∃ a b c,ls=a++b++c ∧
    (∀x∈a,x∉side) ∧ (∀x∈b,x∈side) ∧ (∀x∈c,x∉side)

theorem contiguous {t : Named n m} (ok : Proper t) {c : Cut n m} (member : c∈cuts t) : Interval c.below (vertices t) := by
  induction ok with
  | leaf => contradiction
  | @join l r d gl gr sep il ir =>
    have apart := Finset.disjoint_left.mp sep
    rcases List.mem_cons.mp member with rfl|old
    · exact ⟨vertices l,vertices r,[],by simp [vertices],fun x hx => apart ((AutomaticMarkedMST.vertex_mem l x).mp hx),
        fun x => (AutomaticMarkedMST.vertex_mem r x).mp,by simp⟩
    · rcases List.mem_append.mp old with hl|hr
      · obtain ⟨a,b,z,shape,outA,inB,outZ⟩ := il hl
        refine ⟨a,b,z++vertices r,by simp only [vertices,shape,List.append_assoc],outA,inB,?_⟩
        intro x mem
        exact (List.mem_append.mp mem).elim (outZ x) (fun h into => apart ((ancestry gl hl).1 into) ((AutomaticMarkedMST.vertex_mem r x).mp h))
      · obtain ⟨a,b,z,shape,outA,inB,outZ⟩ := ir hr
        refine ⟨vertices l++a,b,z,by simp only [vertices,shape,List.append_assoc],?_,inB,outZ⟩
        intro x mem
        exact (List.mem_append.mp mem).elim (fun h into => apart ((AutomaticMarkedMST.vertex_mem l x).mp h) ((ancestry gr hr).1 into)) (outA x)

def fundamental {t : Named n m} (ok : Good g ids t) {c : Cut n m} (member : c∈cuts t) :
    Fundamental g t.ids c.id := by
  let side := fun x => decide (x∈c.below)
  suffices first : side (g.edge c.id).x≠side (g.edge c.id).y ∧
      ∀j∈t.ids,side (g.edge j).x≠side (g.edge j).y → j=c.id from ⟨side,first.1,first.2⟩
  induction ok with
  | vertex => contradiction
  | @join l r gl gr d keep src dst sep il ir =>
    have apart := Finset.disjoint_left.mp sep
    rcases List.mem_cons.mp member with eq|old
    · subst c
      constructor
      · apply NativeNamedCuts.dart_different side d
        rw [src,dst]
        simp [side,apart (MSTTreeBuilder.root_mem l),MSTTreeBuilder.root_mem r]
      · intro j seen cross
        rcases List.mem_cons.mp seen with eq|rest
        · exact eq
        · rcases List.mem_append.mp rest with hl|hr
          · obtain ⟨sx,sy⟩ := NativeSpanningIds.endpoints gl j hl
            exact False.elim (cross (by simp [side,apart sx,apart sy]))
          · obtain ⟨sx,sy⟩ := NativeSpanningIds.endpoints gr j hr
            exact False.elim (cross (by simp [side,sx,sy]))
    · rcases List.mem_append.mp old with hl|hr
      · obtain ⟨separates,only⟩ := il hl
        refine ⟨separates,?_⟩
        have prop := ancestry (EulerAncestors.from_graph gl) hl
        have clear (x : Fin n) (into : x∈r.sites) : x∉c.below := fun h => apart (prop.1 h) into
        intro j seen cross
        rcases List.mem_cons.mp seen with eq|more
        · subst j
          exact False.elim (cross (NativeNamedCuts.dart_equal side d (by rw [src,dst]; simp [side,prop.2.2.1,clear _ (MSTTreeBuilder.root_mem r)])))
        · rcases List.mem_append.mp more with hit|hit
          · exact only j hit cross
          · obtain ⟨a,b⟩ := NativeSpanningIds.endpoints gr j hit
            exact False.elim (cross (by simp [side,clear _ a,clear _ b]))
      · obtain ⟨separates,only⟩ := ir hr
        refine ⟨separates,?_⟩
        have prop := ancestry (EulerAncestors.from_graph gr) hr
        have clear (x : Fin n) (into : x∈l.sites) : x∉c.below := fun h => apart into (prop.1 h)
        intro j seen cross
        rcases List.mem_cons.mp seen with eq|more
        · subst j
          exact False.elim (cross (NativeNamedCuts.dart_equal side d (by rw [src,dst]; simp [side,prop.2.2.1,clear _ (MSTTreeBuilder.root_mem l)])))
        · rcases List.mem_append.mp more with hit|hit
          · obtain ⟨a,b⟩ := NativeSpanningIds.endpoints gl j hit
            exact False.elim (cross (by simp [side,clear _ a,clear _ b]))
          · exact only j hit cross

end UndirectedSSSP.NativeNamedPreorderCuts
