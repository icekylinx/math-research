import NativeLargeOwnerPaths
import NativeRetainedCosts

/-! The local large-instance gates use the attained bottleneck of the
actual marked-quotient MST arm. Any original step that changes owner,
changes bottleneck, or leaves a pivot-deleted component pays both
endpoint bottlenecks. All replacements use the same original MST. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeBottlenecks
open scoped NNReal
open LocalArms (Uses)
open TruncatedPrim (Connected Dart tail head Walk)
open OriginalSSSP (Edges)
open Bottleneck (Path)
open NativeLargePivots (Stage)
open NativeLargeOwners (arms kept sites positions)
open NativeLargeOwnerPaths (host)
open ReferenceFineMetrics (Entry Trail)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j)

abbrev radius (x : Fin n) := (arms p x).bottleneck
abbrev Cheap (es : Edges n m) (b : ℝ≥0) (x y : Fin n) := ∃i : Fin m,(es.get i).weight≤b ∧ Uses es x i y

theorem recorded (x : Fin n) : ∃r : Entry n m, ∃vs ids,
    Trail es (kept p) p.marked.get r vs ids ∧ vs.Nodup ∧ r.item.record.site=x ∧
      r.item.host=host p x ∧ r.radius=radius p x ∧ r.length=(arms p x).cost := by
  let slots := ReferenceFineMetrics.table es (kept p) p.marked.get
  obtain ⟨r,look,atX,vs,ids,trail,simple⟩ := NativeLargeOwners.raw p x
  have read : slots.get x=some r := look
  have exists_ : (slots.get x).isSome := by simp [read]
  let record := (slots.get x).get exists_
  have actual : record=r := Option.get_of_mem _ read
  obtain ⟨k,atK,key⟩ := NativeLargeOwners.present p trail.marked
  have hit : (positions p).get record.item.host=some k := by rw [actual,key]
  have present : ((positions p).get record.item.host).isSome := by simp [hit]
  refine ⟨r,vs,ids,trail,simple,atX,?_,congrArg Entry.radius actual.symm,congrArg Entry.length actual.symm⟩
  change r.item.host=(sites p).get (((positions p).get record.item.host).get present)
  rw [Option.get_of_mem present hit,atK]

theorem toward {r : Entry n m} {vs ids} (trail : Trail es (kept p) p.marked.get r vs ids) :
    Path (Cheap es r.radius) r.item.record.site r.item.host := by
  induction trail with
  | root => exact .nil _
  | @step e vs ds x i prior incident _ _ ih =>
    let mx := max e.radius (es.get i).weight
    exact .cons ⟨i,le_max_right _ _,incident.reverse⟩
      (ih.mono (fun ⟨t,low,use_⟩ => ⟨t,low.trans (le_max_left _ _),use_⟩))

theorem attained (x : Fin n) : Path (Cheap es (radius p x)) x (host p x) := by
  obtain ⟨r,_,_,trail,_,atX,root,fee,_⟩ := recorded p x
  simpa only [atX,root,fee] using toward p trail

theorem lowest {x z : Fin n} {b : ℝ≥0} (pivot : p.marked.get z=true) (walk : Path (Cheap es b) x z) :
    radius p x≤b := by
  obtain ⟨r,_,_,trail,simple,atX,_,fee,_⟩ := recorded p x
  rw [←fee]
  exact ReferenceFineMinimax.route_radius_le (ReferenceMarkedForest.first_connected es p.marked.get s conn)
    trail simple pivot (atX.symm ▸ walk)

theorem at_pivot {x : Fin n} (pivot : p.marked.get x=true) : radius p x=0 :=
  le_antisymm (lowest p pivot (.nil _)) zero_le

theorem crosses {x y : Fin n} {b : ℝ≥0} (different : host p x≠host p y) (walk : Path (Cheap es b) x y) :
    radius p x≤b := by
  obtain ⟨r,_,_,a,simple,l,o,w,_⟩ := recorded p x
  obtain ⟨q,_,_,b',_,r',e,_,_⟩ := recorded p y
  rw [←w]
  exact ReferenceFineMinimax.crossing_radius (ReferenceMarkedForest.first_connected es p.marked.get s conn) a b' simple
    (by rwa [o,e]) (by rwa [l,r'])

theorem transfer {x y : Fin n} {b : ℝ≥0} (walk : Path (Cheap es b) x y) : radius p x≤max b (radius p y) := by
  apply lowest p (NativeLargeOwnerPaths.path p y).1
  apply (walk.mono (fun ⟨i,lo,e⟩ => ⟨i,lo.trans (le_max_left ..),e⟩)).append
  exact (attained p y).mono (fun ⟨i,lo,e⟩ => ⟨i,lo.trans (le_max_right ..),e⟩)

theorem reverse {x y : Fin n} {b : ℝ≥0} (walk : Path (Cheap es b) x y) : Path (Cheap es b) y x := by
  apply Kruskal.reverse_path _ walk
  exact fun ⟨i,cheap,inc⟩ => ⟨i,cheap,inc.reverse⟩

theorem paid {x y : Fin n} {b : ℝ≥0} (walk : Path (Cheap es b) x y)
    (change : radius p x≠radius p y ∨ host p x≠host p y) : max (radius p x) (radius p y)≤b := by
  have back := reverse walk
  rcases change with radii|owners
  · by_cases a : radius p x≤b
    · exact max_le a ((transfer p back).trans (max_le le_rfl a))
    · have eq : radius p x=radius p y := by
        apply le_antisymm
        · rcases le_max_iff.mp (transfer p walk) with low|low
          · exact False.elim (a low)
          · exact low
        · simpa [max_eq_right (le_of_not_ge a)] using transfer p back
      exact False.elim (radii eq)
  · exact max_le (crosses p owners walk) (crosses p (Ne.symm owners) back)

def TreeStep (b : ℝ≥0) (x y : Fin n) := ∃d : Dart m,d.1∈p.mst.tree.ids ∧ (es.get d.1).weight≤b ∧
  tail (OriginalLocal.tagged es) d=x ∧ head (OriginalLocal.tagged es) d=y

theorem as_row {x y : Fin n} {b : ℝ≥0} (step : TreeStep p b x y) : Cheap es b x y := by
  obtain ⟨⟨i,face⟩,_,cost,a,b'⟩ := step
  refine ⟨i,cost,_,rfl,rfl,?_⟩
  cases face
  · exact .inl ⟨a,b'⟩
  · exact .inr ⟨b',a⟩

theorem replacement (i : Fin m) : Path (TreeStep p (es.get i).weight) (es.get i).left (es.get i).right := by
  let g := OriginalLocal.tagged es
  have fromRoot (x : Fin n) : Walk g p.mst.tree.ids p.mst.tree.root x :=
    ReferenceOwnerCoverage.named_span p.mst.valid (p.mst.allSites ▸ Finset.mem_univ x)
  have flip {x y : Fin n} (route : Walk g p.mst.tree.ids x y) : Walk g p.mst.tree.ids y x := by
    apply Kruskal.reverse_path _ route
    rintro u v ⟨⟨k,f⟩,ok,rfl,rfl⟩
    exact ⟨(k,!f),ok,by cases f <;> rfl,by cases f <;> rfl⟩
  have joined := (flip (fromRoot (es.get i).left)).append (fromRoot (es.get i).right)
  have cut := MSTCutReplacement.replacement g p.mst.tree.ids.toFinset i (fun k h =>
    (HandledPrimMST.four g conn).witnessed k (ReferenceOwnerRadii.named_in_selected p.mst.valid (List.mem_toFinset.mp h)))
    (joined.mono (fun ⟨d,h,a,b⟩ => ⟨d,List.mem_toFinset.mpr h,a,b⟩))
  apply cut.mono
  rintro x y ⟨d,atD,a,b⟩
  obtain ⟨member,lex⟩ := Finset.mem_filter.mp atD
  change toLex ((es.get d.1).weight,d.1)≤toLex ((es.get i).weight,i) at lex
  rcases Prod.Lex.toLex_le_toLex.mp lex with less|⟨same,_⟩
  · exact ⟨d,List.mem_toFinset.mp member,less.le,a,b⟩
  · exact ⟨d,List.mem_toFinset.mp member,same.le,a,b⟩

def Separated (x y : Fin n) : Prop := p.marked.get x=true ∨ p.marked.get y=true ∨ ¬Path (NativeLargePivots.Step p) x y

private theorem free {x : Fin n} {b : ℝ≥0} (high : b<radius p x) : p.marked.get x=false := by
  apply Bool.eq_false_iff.mpr
  intro flag
  rw [at_pivot p flag] at high
  exact (not_lt_of_ge zero_le) high

private theorem inside {x y : Fin n} {b : ℝ≥0} (walk : Path (TreeStep p b) x y) (high : b<radius p x) :
    Path (NativeLargePivots.Step p) x y ∧ b<radius p y := by
  induction walk with
  | nil => exact ⟨.nil _,high⟩
  | @cons x y z edge _ ih =>
    have change : radius p x=radius p y := by
      by_contra diff
      exact (not_le_of_gt high) ((le_max_left ..).trans (paid p (.cons (as_row p edge) (.nil _)) (.inl diff)))
    have next := change ▸ high
    obtain ⟨rest,above⟩ := ih next
    obtain ⟨d,listed,_,a,b'⟩ := edge
    exact ⟨.cons ⟨d,listed,a,b',free p high,free p next⟩ rest,above⟩

theorem separated (i : Fin m) (apart : Separated p (es.get i).left (es.get i).right) :
    max (radius p (es.get i).left) (radius p (es.get i).right)≤(es.get i).weight := by
  have price := (replacement p i).mono (fun e => as_row p e)
  have left : radius p (es.get i).left≤(es.get i).weight := by
    by_contra! high
    obtain ⟨route,high'⟩ := inside p (replacement p i) high
    rcases apart with yes|yes|no
    · exact Bool.noConfusion ((free p high).symm.trans yes)
    · exact Bool.noConfusion ((free p high').symm.trans yes)
    · exact no route
  exact max_le left ((transfer p (reverse price)).trans (max_le le_rfl left))

end UndirectedSSSP.NativeLargeBottlenecks
