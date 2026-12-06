import NativeCertificateGraph

/-! In a rooted forest with exactly one fewer indexed edge than
vertices, every indexed physical or root edge occurs in the stored
tree. This rules out an extra non-tree edge in the metric queries. -/

namespace UndirectedSSSP.NativeSpanningIds
open TruncatedPrim (Graph Dart tail head)
open MSTTreeBuilder (Named Good)
variable {n m : Nat} {W : Type*} {g : Graph n m W} {ids : List (Fin m)} {t : Named n m}

theorem endpoints (ok : Good g ids t) (i : Fin m) (held : i∈t.ids) :
    (g.edge i).x∈t.sites ∧ (g.edge i).y∈t.sites := by
  induction ok with
  | vertex => contradiction
  | @join l r gl gr d numbered src dst sep il ir =>
    rcases List.mem_cons.mp held with eq|rest
    · subst i
      have left := Finset.mem_union_left r.sites (MSTTreeBuilder.root_mem l)
      have right := Finset.mem_union_right l.sites (MSTTreeBuilder.root_mem r)
      obtain ⟨k,side⟩ := d
      cases side
      · change (g.edge k).x=l.root at src
        change (g.edge k).y=r.root at dst
        exact ⟨src.symm ▸ left,dst.symm ▸ right⟩
      · change (g.edge k).y=l.root at src
        change (g.edge k).x=r.root at dst
        exact ⟨dst.symm ▸ right,src.symm ▸ left⟩
    · rcases List.mem_append.mp rest with either|either
      · obtain ⟨a,b⟩ := il either
        exact ⟨Finset.mem_union_left _ a,Finset.mem_union_left _ b⟩
      · obtain ⟨a,b⟩ := ir either
        exact ⟨Finset.mem_union_right _ a,Finset.mem_union_right _ b⟩

theorem separate (ok : Good g ids t) : t.ids.Nodup := by
  induction ok with
  | vertex => exact List.nodup_nil
  | @join l r gl gr d numbered src dst sep il ir =>
    have apart := Finset.disjoint_left.mp sep
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_append.mpr ⟨il,ir,?_⟩⟩
    · rcases d with ⟨i,side⟩
      rintro inside
      rcases List.mem_append.mp inside with inL|inR
      · obtain ⟨x,y⟩ := endpoints gl i inL
        have atRight : head g (i,side)∈r.sites := dst ▸ MSTTreeBuilder.root_mem r
        cases side
        · exact apart y atRight
        · exact apart x atRight
      · obtain ⟨x,y⟩ := endpoints gr i inR
        have atLeft : tail g (i,side)∈l.sites := src ▸ MSTTreeBuilder.root_mem l
        cases side
        · exact apart atLeft x
        · exact apart atLeft y
    · intro a inL c inR same
      subst c
      exact apart (endpoints gl a inL).1 (endpoints gr a inR).1

theorem cardinal (ok : Good g ids t) : t.ids.length+1=t.sites.card := by
  induction ok with
  | vertex => simp [Named.ids,Named.sites]
  | join a b d _ _ _ sep il ir =>
    simp only [Named.ids,Named.sites,List.length_cons,List.length_append,Finset.card_union_of_disjoint sep]
    omega

theorem every (ok : Good g ids t) (allSites : t.sites=Finset.univ) (tight : m+1=n) (i : Fin m) : i∈t.ids := by
  have count := cardinal ok
  rw [allSites,Finset.card_univ,Fintype.card_fin] at count
  have full : t.ids.toFinset=Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup (separate ok),Fintype.card_fin]
    omega)
  exact List.mem_toFinset.mp (full ▸ Finset.mem_univ i)

end UndirectedSSSP.NativeSpanningIds
