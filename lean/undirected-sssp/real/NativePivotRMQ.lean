import NativeLocalCorridorRows
import NativeClockLCA

/-! A shared strict or inclusive cutoff query for a sorted named merge
forest. One DFS records each original vertex's integer Euler offset and
root. After preprocessing, one root comparison and one range-minimum
query select the attained merger price for a pair of distinct names.
Equal names pass every cutoff. -/
noncomputable section
namespace UndirectedSSSP.NativePivotRMQ

open NativeMergeHierarchy (Tree State Valid Link Arc Class)
open MarkTree (Site)
open NativeClockLCA (offset size)
open NativeVirtualRosters (lca)
open NativeBaseCuts (mark)
open Bottleneck (Path)
variable {n : Nat} {I : Type*}

private theorem price_in (t : Tree n I ℝ) (x y : Site (t.erase mark)) (ne : x≠y) :
    ∃e∈t.links,e.height=(lca x y).height := by
  induction t with
  | leaf v => cases x; cases y; exact False.elim (ne rfl)
  | join l e r il ir =>
    cases x <;> cases y
    · obtain ⟨f,mem,p⟩ := il _ _ (fun h => ne (congrArg Site.left h))
      exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ mem),p⟩
    · exact ⟨e,List.mem_cons_self,rfl⟩
    · exact ⟨e,List.mem_cons_self,rfl⟩
    · obtain ⟨f,mem,p⟩ := ir _ _ (fun h => ne (congrArg Site.right h))
      exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_right _ mem),p⟩

private theorem witnesses (allow : ℝ→Prop) (down : ∀ {a b},a≤b → allow b → allow a)
    (t : Tree n I ℝ) (ordered : t.Ordered) {x y : Fin n} (cut : t.Cut allow x y) :
    ∃ a b : Site (t.erase mark),t.name mark a=x ∧ t.name mark b=y ∧ (a=b ∨ allow (lca a b).height) := by
  induction t with
  | leaf v => exact ⟨.vertex _,.vertex _,cut.1.symm,cut.2.symm,.inl rfl⟩
  | join l e r il ir =>
    obtain ⟨lo,ro,prices⟩ := ordered
    rcases cut with low | high | ⟨paid,first,second⟩
    · obtain ⟨a,b,h,k,same|fee⟩ := il lo low
      · exact ⟨.left a,.left b,h,k,.inl (congrArg Site.left same)⟩
      · exact ⟨.left a,.left b,h,k,.inr fee⟩
    · obtain ⟨a,b,h,k,same|fee⟩ := ir ro high
      · exact ⟨.right a,.right b,h,k,.inl (congrArg Site.right same)⟩
      · exact ⟨.right a,.right b,h,k,.inr fee⟩
    · let t := Tree.join l e r
      obtain ⟨a,h⟩ := t.name_surj mark first
      obtain ⟨b,k⟩ := t.name_surj mark second
      refine ⟨a,b,h,k,?_⟩
      by_cases eq : a=b
      · exact .inl eq
      · obtain ⟨f,mem,p⟩ := price_in t a b eq
        rw [←p]
        rcases List.mem_cons.mp mem with rfl | rest
        · exact .inr paid
        · exact .inr (down (prices _ rest) paid)

private theorem realize (allow : ℝ→Prop) (t : Tree n I ℝ) (a b : Site (t.erase mark))
    (pay : a=b ∨ allow (lca a b).height) : t.Cut allow (t.name mark a) (t.name mark b) := by
  induction t with
  | leaf v => cases a; cases b; exact ⟨rfl,rfl⟩
  | join l e r il ir =>
    cases a <;> cases b
    · exact .inl (il _ _ (pay.imp_left Site.left.inj))
    · rename_i x y
      refine .inr (.inr ⟨?_,List.mem_append_left _ (l.name_mem mark x),List.mem_append_right _ (r.name_mem mark y)⟩)
      exact pay.elim (fun q => by cases q) id
    · rename_i x y
      refine .inr (.inr ⟨?_,List.mem_append_right _ (r.name_mem mark x),List.mem_append_left _ (l.name_mem mark y)⟩)
      exact pay.elim (fun q => by cases q) id
    · exact .inr (.inl (ir _ _ (pay.imp_left Site.right.inj)))

theorem site_cut (allow : ℝ→Prop) (down : ∀ {a b},a≤b → allow b → allow a)
    (t : Tree n I ℝ) (ord : t.Ordered) (nd : t.leaves.Nodup) (a b : Site (t.erase mark)) :
    t.Cut allow (t.name mark a) (t.name mark b) ↔ a=b ∨ allow (lca a b).height := by
  refine ⟨?_,realize allow t a b⟩
  intro cut
  obtain ⟨u,v,x,y,fee⟩ := witnesses allow down t ord cut
  rwa [t.name_injective mark nd x,t.name_injective mark nd y] at fee

abbrev Slots (n : Nat) := Vector (Option (Fin n × Nat)) n

/-- A direct-address pass carrying the next Euler event number. -/
def scatter (root : Fin n) : Tree n I ℝ → Nat → Slots n → Nat × Slots n
  | .leaf x,k,tab => (k+1,tab.set x.val (some (root,k)) x.isLt)
  | .join l _ r,k,tab =>
    let left := scatter root l (k+1) tab
    let right := scatter root r (left.1+1) left.2
    (right.1+1,right.2)

theorem next (r : Fin n) (t : Tree n I ℝ) (k : Nat) (tab : Slots n) :
    (scatter r t k tab).1=k+size (t.erase mark) := by
  induction t generalizing k tab with
  | leaf => rfl
  | join l e h il ir => simp only [scatter,il,ir,Tree.erase,size]; omega

private theorem other (r : Fin n) (t : Tree n I ℝ) (k : Nat) (tab : Slots n) {v : Fin n} (no : v∉t.leaves) :
    (scatter r t k tab).2.get v=tab.get v := by
  induction t generalizing k tab with
  | leaf x =>
    exact Vector.getElem_set_ne x.isLt v.isLt (fun eq => no (List.mem_singleton.mpr (Fin.ext eq.symm)))
  | join l _ h il ir =>
    exact (ir _ _ (fun mem => no (List.mem_append_right _ mem))).trans
      (il _ _ (fun mem => no (List.mem_append_left _ mem)))

theorem recorded (r : Fin n) (t : Tree n I ℝ) (nd : t.leaves.Nodup) (a : Site (t.erase mark))
    (k : Nat) (tab : Slots n) :
    (scatter r t k tab).2.get (t.name mark a)=some (r,k+offset a) := by
  induction t generalizing k tab with
  | leaf v =>
    cases a
    change (tab.set v.val (some (r,k)) v.isLt).get v=some (r,k+0)
    exact Vector.getElem_set_self v.isLt
  | join l e h il ir =>
    have unique := List.nodup_append.mp nd
    cases a with
    | left x =>
      apply (other r h _ _ (fun mem => unique.2.2 _ (l.name_mem mark x) _ mem rfl)).trans
      simpa [offset,Nat.add_assoc] using il unique.1 x (k+1) tab
    | right x =>
      change (scatter r h ((scatter r l (k+1) tab).1+1) (scatter r l (k+1) tab).2).2.get (h.name mark x)=_
      rw [ir unique.2.1,next]
      simp only [offset]
      congr 2
      omega

private def writeRoot (state : State n I ℝ) (tab : Slots n) (r : Fin n) : Slots n :=
  match state.trees.get r with
  | none => tab
  | some t => (scatter r t 0 tab).2

def positions (state : State n I ℝ) : Slots n :=
  (List.finRange n).foldl (writeRoot state) (Vector.replicate n none)

theorem slot (state : State n I ℝ) (valid : Valid state) (r : Fin n) (t : Tree n I ℝ)
    (hit : state.trees.get r=some t) (a : Site (t.erase mark)) :
    (positions state).get (t.name mark a)=some (r,offset a) := by
  let v := t.name mark a
  have store (tab : Slots n) (roots : List (Fin n)) (sighted : r∈roots ∨ tab.get v=some (r,offset a)) :
      (roots.foldl (writeRoot state) tab).get v=some (r,offset a) := by
    induction roots generalizing tab with
    | nil => simpa using sighted
    | cons j rest ih =>
      apply ih
      by_cases same : r=j
      · subst j; right
        simpa only [writeRoot,hit,Nat.zero_add] using recorded r t (valid.unique r t hit) a 0 tab
      · rcases sighted with found | old
        · exact .inl ((List.mem_cons.mp found).resolve_left same)
        · right
          unfold writeRoot
          cases hj : state.trees.get j with
          | none => exact old
          | some u =>
            apply (other j u 0 tab ?_).trans old
            intro mem
            obtain ⟨b,hb⟩ := u.name_surj mark mem
            have one := NativeBaseCuts.get_embed state valid r t hit a
            have two := NativeBaseCuts.get_embed state valid j u hj b
            rw [hb] at two
            exact same (Fin.ext (congrArg OrderedCuts.Location.tree (one.symm.trans two)))
  exact store _ _ (.inl (List.mem_finRange _))

abbrev Entry (n : Nat) (I : Type*) := (t : Tree n I ℝ) × NativeClockLCA.Index (t.erase mark)

def banks (state : State n I ℝ) : Vector (Option (Entry n I)) n :=
  state.trees.map (Option.map (fun t => ⟨t,NativeClockLCA.prepare (t.erase mark)⟩))

structure Index (n : Nat) (I : Type*) where
  slots : Slots n
  roots : Vector (Option (Entry n I)) n

def prepare (state : State n I ℝ) : Index n I := ⟨positions state,banks state⟩

def test (idx : Index n I) (allow : ℝ → Bool) (u v : Fin n) : Bool := Id.run do
  if u=v then return true
  let some (r,i) := idx.slots.get u | return false
  let some (j,k) := idx.slots.get v | return false
  if r≠j then return false
  let some row := idx.roots.get r | return false
  return allow (NativeClockLCA.query row.2 i k).2

private theorem at_root (state : State n I ℝ) (valid : Valid state) (r : Fin n) (t : Tree n I ℝ)
    (hit : state.trees.get r=some t) (a b : Site (t.erase mark)) (allow : ℝ→Bool) :
    test (prepare state) allow (t.name mark a) (t.name mark b)=true ↔ a=b ∨ allow (lca a b).height=true := by
  have bank : (banks state).get r = some (⟨t,NativeClockLCA.prepare (t.erase mark)⟩ : Entry n I) := by
    change (state.trees.map _)[r.val]=some _
    rw [Vector.getElem_map,show state.trees[r.val]=some t from hit]
    rfl
  by_cases eq : a=b
  · subst b
    simp [test]
  · have diff := (t.name_injective mark (valid.unique r t hit)).ne eq
    simp [test,prepare,diff,slot state valid r t hit,bank,NativeClockLCA.query_correct,eq]

theorem exact (ls : List (Link n I ℝ)) (sorted : ls.Pairwise (fun a b => a.height≤b.height)) (allow : ℝ→Bool)
    (down : ∀ {a b},a≤b → allow b=true → allow a=true) (u v : Fin n) :
    test (prepare (NativeMergeHierarchy.build ls)) allow u v=true ↔ Path (Arc ls (fun w => allow w=true)) u v := by
  let st := NativeMergeHierarchy.build ls
  let good := NativeMergeHierarchy.build_valid ls
  rw [←NativeMergeHierarchy.build_exact ls sorted _ down]
  obtain ⟨r,t,ht,a,ha,_⟩ := NativeBaseCuts.table_named st good u
  obtain ⟨j,h,hh,b,hb,_⟩ := NativeBaseCuts.table_named st good v
  obtain rfl := ha
  obtain rfl := hb
  by_cases eq : r=j
  · subst j
    obtain rfl := Option.some.inj (ht.symm.trans hh)
    apply (at_root st good r t ht a b _).trans
    have law := site_cut (fun w => allow w=true) down t ((NativeMergeHierarchy.build_history ls sorted).ordered r t ht) (good.unique r t ht) a b
    refine ⟨fun h => ⟨r,t,ht,law.mpr h⟩,?_⟩
    rintro ⟨z,c,read,cut⟩
    obtain ⟨av,_⟩ := c.cut_inside _ cut
    obtain ⟨d,hd⟩ := c.name_surj mark av
    have one := NativeBaseCuts.get_embed st good r t ht a
    have two := NativeBaseCuts.get_embed st good z c read d
    rw [hd] at two
    obtain rfl : r=z := Fin.ext (congrArg OrderedCuts.Location.tree (one.symm.trans two))
    obtain rfl := Option.some.inj (ht.symm.trans read)
    exact law.mp cut
  · have dis : t.name mark a≠h.name mark b := by
      intro e
      have first := NativeBaseCuts.get_embed st good r t ht a
      have second := NativeBaseCuts.get_embed st good j h hh b
      rw [e] at first
      exact eq (Fin.ext (congrArg OrderedCuts.Location.tree (first.symm.trans second)))
    have result : test (prepare st) allow (t.name mark a) (h.name mark b)=false := by
      simp [test,prepare,dis,slot st good r t ht,slot st good j h hh,eq]
    rw [result]
    refine iff_of_false (by decide) ?_
    rintro ⟨z,c,read,cut⟩
    obtain ⟨av,bv⟩ := c.cut_inside _ cut
    obtain ⟨ca,ha⟩ := c.name_surj mark av
    obtain ⟨cb,hb⟩ := c.name_surj mark bv
    have a1 := NativeBaseCuts.get_embed st good r t ht a
    have b1 := NativeBaseCuts.get_embed st good j h hh b
    have a2 := NativeBaseCuts.get_embed st good z c read ca
    have b2 := NativeBaseCuts.get_embed st good z c read cb
    rw [ha] at a2
    rw [hb] at b2
    exact eq (Fin.ext ((congrArg OrderedCuts.Location.tree (a1.symm.trans a2)).trans
      (congrArg OrderedCuts.Location.tree (b1.symm.trans b2)).symm))

end UndirectedSSSP.NativePivotRMQ
