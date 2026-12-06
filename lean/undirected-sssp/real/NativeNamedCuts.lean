import NativeSpanningIds
import ReferenceOwnerSeparation

/-! Fundamental cuts of any actual rooted named tree. The construction
uses its disjoint physical subtrees and original edge IDs; it does not
require a second MST computation or a tie-breaking order on prices. -/
noncomputable section
namespace UndirectedSSSP.NativeNamedCuts
open TruncatedPrim (Graph Dart tail head)
open MSTTreeBuilder (Named Good)
open ReferenceOwnerSeparation (Fundamental)
variable {n m : Nat} {W : Type*} {g : Graph n m W} {ids : List (Fin m)} {t : Named n m}

theorem dart_equal (side : Fin n→Bool) (d : Dart m)
    (same : side (tail g d)=side (head g d)) : side (g.edge d.1).x=side (g.edge d.1).y := by
  rcases d with ⟨i,face⟩
  cases face
  · exact same
  · exact same.symm

theorem dart_different (side : Fin n→Bool) (d : Dart m)
    (different : side (tail g d)≠side (head g d)) : side (g.edge d.1).x≠side (g.edge d.1).y := by
  rcases d with ⟨i,face⟩
  cases face
  · exact different
  · exact Ne.symm different

theorem actual (ok : Good g ids t) (i : Fin m) (listed : i∈t.ids) : Nonempty (Fundamental g t.ids i) := by
  induction ok generalizing i with
  | vertex => contradiction
  | @join l r gl gr d retained src dst sep il ir =>
    have apart := Finset.disjoint_left.mp sep
    have lroot := MSTTreeBuilder.root_mem l
    have rroot := MSTTreeBuilder.root_mem r
    have lout : l.root∉r.sites := apart lroot
    have rout : r.root∉l.sites := fun h => apart h rroot
    rcases List.mem_cons.mp listed with rfl|rest
    · let side : Fin n→Bool := fun x => decide (x∈r.sites)
      refine ⟨⟨side,dart_different side d ?_,?_⟩⟩
      · rw [src,dst]
        simp [side,lout,rroot]
      · intro j inTree crossing
        rcases List.mem_cons.mp inTree with eq|rest
        · exact eq
        · rcases List.mem_append.mp rest with atL|atR
          · obtain ⟨x,y⟩ := NativeSpanningIds.endpoints gl j atL
            exact (crossing (by simp [side,apart x,apart y])).elim
          · obtain ⟨x,y⟩ := NativeSpanningIds.endpoints gr j atR
            exact (crossing (by simp [side,x,y])).elim
    · rcases List.mem_append.mp rest with atL|atR
      · obtain ⟨part⟩ := il i atL
        let side : Fin n→Bool := fun x => if x∈l.sites then part.side x else part.side l.root
        obtain ⟨ix,iy⟩ := NativeSpanningIds.endpoints gl i atL
        refine ⟨⟨side,by simpa [side,ix,iy] using part.separates,?_⟩⟩
        intro j inTree crossing
        rcases List.mem_cons.mp inTree with eq|rest
        · subst j
          exact (crossing (dart_equal side d (by rw [src,dst];simp [side,rout]))).elim
        · rcases List.mem_append.mp rest with atL|atR
          · obtain ⟨x,y⟩ := NativeSpanningIds.endpoints gl j atL
            exact part.only j atL (by simpa [side,x,y] using crossing)
          · obtain ⟨x,y⟩ := NativeSpanningIds.endpoints gr j atR
            have xo : (g.edge j).x∉l.sites := fun h => apart h x
            have yo : (g.edge j).y∉l.sites := fun h => apart h y
            exact (crossing (by simp [side,xo,yo])).elim
      · obtain ⟨part⟩ := ir i atR
        let side : Fin n→Bool := fun x => if x∈r.sites then part.side x else part.side r.root
        obtain ⟨ix,iy⟩ := NativeSpanningIds.endpoints gr i atR
        refine ⟨⟨side,by simpa [side,ix,iy] using part.separates,?_⟩⟩
        intro j inTree crossing
        rcases List.mem_cons.mp inTree with eq|rest
        · subst j
          exact (crossing (dart_equal side d (by rw [src,dst];simp [side,lout]))).elim
        · rcases List.mem_append.mp rest with atL|atR
          · obtain ⟨x,y⟩ := NativeSpanningIds.endpoints gl j atL
            exact (crossing (by simp [side,apart x,apart y])).elim
          · obtain ⟨x,y⟩ := NativeSpanningIds.endpoints gr j atR
            exact part.only j atR (by simpa [side,x,y] using crossing)

theorem crosses (part : Fundamental g ids i) {x y : Fin n}
    (path : TruncatedPrim.Walk g ids x y) (different : part.side x≠part.side y) :
    ∃d : Dart m,d.1=i ∧ d.1∈ids := by
  induction path with
  | nil => contradiction
  | @cons x y z arc _ ih =>
    obtain ⟨d,keep,src,dst⟩ := arc
    by_cases same : part.side x=part.side y
    · exact ih (fun eq => different (same.trans eq))
    · exact ⟨d,part.only d.1 keep (dart_different part.side d (by rwa [src,dst])),keep⟩

end UndirectedSSSP.NativeNamedCuts
