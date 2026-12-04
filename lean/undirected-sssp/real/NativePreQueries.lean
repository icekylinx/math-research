import NativeGroupRequests

/-! One component request per nontrivial planning pair, at its actual
meeting boundary or the final root boundary. Both endpoints have genuine
catalog descriptors at that boundary. -/
noncomputable section
namespace UndirectedSSSP.NativePreQueries
open NativeMergeHierarchy (Tree Link Class)
open NativeIntegerRouting (Request)
open NativeBucketQueries (Ask)
open NativeCatalogBoundaries (catalog cut trees)
variable {n b d k : Nat} {I : Type*}

def ask (idx : NativeForestLCA.Index n k) (r : Request n (Fin d)) : Option (Ask n b (Fin d)) :=
  if r.tail=r.head then none else
  match NativeForestLCA.query idx r.tail r.head with
  | none => some ⟨r.id,⟨b,by omega⟩,r.tail,r.head⟩
  | some h => some ⟨r.id,NativeIntegerRouting.boundary h b,r.tail,r.head⟩

def queries (rows : List (Link n I (Fin b))) (rs : List (Request n (Fin d))) : List (Ask n b (Fin d)) :=
  let idx := NativeIntegerRouting.index rows
  rs.filterMap (ask idx)

theorem ids (idx : NativeForestLCA.Index n k) (rs : List (Request n (Fin d))) :
    ((rs.filterMap (ask (b:=b) idx)).map Ask.id)=
      (rs.filter (fun r => decide (r.tail≠r.head))).map Request.id := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases equal : r.tail=r.head
    · simp [ask,equal,ih]
    · cases found : NativeForestLCA.query idx r.tail r.head <;> simp [ask,equal,found,ih]

theorem unique (rows : List (Link n I (Fin b))) (rs : List (Request n (Fin d)))
    (numbered : (rs.map Request.id).Nodup) : ((queries rows rs).map Ask.id).Nodup := by
  rw [queries,ids]
  exact numbered.sublist ((List.filter_sublist).map _)

theorem count (rows : List (Link n I (Fin b))) (rs : List (Request n (Fin d))) :
    (queries rows rs).length≤rs.length := List.length_filterMap_le _ _

theorem root (rows : List (Link n I (Fin b))) (x : Fin n) :
    ∃a : NativeGroupKeys.Member rows,a.val.parent=none ∧ (cut rows a).val=b ∧ x∈a.val.tree.leaves := by
  have present : x∈(trees rows).flatMap Tree.leaves :=
    (NativeForestVolume.all_names _ (NativeIntegerRouting.good rows)).mem_iff.mpr (List.mem_finRange x)
  obtain ⟨t,seen,inside⟩ := List.mem_flatMap.mp present
  have all : t∈NativeGroupChildren.selected none (catalog rows).entries := by
    change t∈NativeGroupChildren.selected none (NativeForestCatalog.run (trees rows) 0 []).entries
    rw [NativeCatalogBoundaries.roots]
    simpa only [NativeGroupChildren.selected,List.filter_nil,List.map_nil,List.append_nil,List.mem_reverse] using seen
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp all
  obtain ⟨atA,parent⟩ := List.mem_filter.mp mem
  have pa := of_decide_eq_true parent
  exact ⟨⟨a,atA⟩,pa,NativeCatalogBoundaries.cut_root rows ⟨a,atA⟩ pa,eq ▸ inside⟩

theorem reverse (t : Tree n I Nat) (allow : Nat → Prop) (x y : Fin n) :
    t.Cut allow x y → t.Cut allow y x := by
  induction t with
  | leaf z => exact And.symm
  | join l e r il ir =>
    rintro (left|right|⟨ok,atX,atY⟩)
    · exact .inl (il left)
    · exact .inr (.inl (ir right))
    · exact .inr (.inr ⟨ok,atY,atX⟩)

theorem class_reverse (rows : List (Link n I (Fin b))) (allow : Nat → Prop) (x y : Fin n) :
    Class (NativeIntegerRouting.state rows) allow x y → Class (NativeIntegerRouting.state rows) allow y x := by
  rintro ⟨r,t,read,cut⟩
  exact ⟨r,t,read,reverse t allow x y cut⟩

theorem covered (rows : List (Link n I (Fin b))) (rs : List (Request n (Fin d)))
    (q : Ask n b (Fin d)) (present : q∈queries rows rs) :
    ∃a z : NativeGroupKeys.Member rows,cut rows a=q.cut ∧ cut rows z=q.cut ∧
      q.tail∈a.val.tree.leaves ∧ q.head∈z.val.tree.leaves := by
  obtain ⟨r,_,produced⟩ := List.mem_filterMap.mp present
  by_cases different : r.tail=r.head
  · simp [ask,different] at produced
  · cases known : NativeForestLCA.query (NativeIntegerRouting.index rows) r.tail r.head with
    | none =>
      have eq : (⟨r.id,⟨b,by omega⟩,r.tail,r.head⟩ : Ask n b (Fin d))=q := by simpa [ask,different,known] using produced
      subst q
      obtain ⟨a,_,ac,ax⟩ := root rows r.tail
      obtain ⟨z,_,zc,zy⟩ := root rows r.head
      exact ⟨a,z,Fin.ext ac,Fin.ext zc,ax,zy⟩
    | some h =>
      have eq : (⟨r.id,NativeIntegerRouting.boundary h b,r.tail,r.head⟩ : Ask n b (Fin d))=q :=
        by simpa [ask,different,known] using produced
      subst q
      have hb := NativeIntegerRouting.bounded rows r.tail r.head different h known
      have boundary : (NativeIntegerRouting.boundary h b).val=h := Nat.min_eq_left hb.le
      obtain ⟨apart,together⟩ := NativeIntegerRouting.meeting rows r.tail r.head different h known
      obtain ⟨a,ap,ax⟩ := NativeMeetingChildren.descriptor rows h r.tail r.head together apart
      obtain ⟨z,zp,zy⟩ := NativeMeetingChildren.descriptor rows h r.head r.tail
        (class_reverse rows _ _ _ together) (fun back => apart (class_reverse rows _ _ _ back))
      have cut_of (a : NativeGroupKeys.Member rows) (p : a.val.parent.map Prod.snd=some h) :
          cut rows a=NativeIntegerRouting.boundary h b := by
        apply Fin.ext
        rw [boundary]
        cases pa : a.val.parent with
        | none => simp [pa] at p
        | some parent =>
          have value : parent.2=h := by simpa [pa] using p
          exact (NativeCatalogBoundaries.cut_child rows a parent pa).trans value
      exact ⟨a,z,cut_of a ap,cut_of z zp,ax,zy⟩

end UndirectedSSSP.NativePreQueries
