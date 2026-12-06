import NativeMergeIndex
import NativeOldRegistration

/-! Realize an ordinary merge forest as old clock roots. A depth-first scan
puts each numbered leaf into its own array slot. Whenever two names share
an inclusive cut, the resulting physical addresses pass the old test. -/

noncomputable section

namespace UndirectedSSSP.NativeBaseCuts

open NativeMergeHierarchy (Link Tree State)
open MarkTree (Site)
open OrderedCuts (Location)
variable {n : Nat} {I : Type*}

abbrev mark (_ : Fin n) := false

def family (state : State n I ℝ) (r : Nat) : MarkTree.Tree ℝ :=
  if h : r < n then ((state.trees.get ⟨r,h⟩).map (Tree.erase mark)).getD (.vertex false)
  else .vertex false

theorem family_read (state : State n I ℝ) (r : Fin n) (t : Tree n I ℝ)
    (read : state.trees.get r=some t) : family state r.val=t.erase mark := by
  simp [family,r.isLt,read]

def embed (state : State n I ℝ) (r : Fin n) (t : Tree n I ℝ)
    (read : state.trees.get r=some t) (u : Site (t.erase mark)) : Location (family state) :=
  ⟨r.val,(family_read state r t read).symm ▸ u⟩

def Names (state : State n I ℝ) (x : Fin n) (a : Location (family state)) : Prop :=
  ∃ (r : Fin n) (t : Tree n I ℝ) (read : state.trees.get r=some t) (u : Site (t.erase mark)),
    t.name mark u=x ∧ a=embed state r t read u

theorem Names.unique {state : State n I ℝ} (valid : NativeMergeHierarchy.Valid state) {x : Fin n}
    {a b : Location (family state)} (first : Names state x a) (second : Names state x b) : a=b := by
  obtain ⟨r,t,read,u,ux,rfl⟩ := first
  obtain ⟨r',t',read',u',ux',rfl⟩ := second
  have l := (valid.cells r x).1 ⟨t,read,ux ▸ t.name_mem mark u⟩
  have h := (valid.cells r' x).1 ⟨t',read',ux' ▸ t'.name_mem mark u'⟩
  obtain rfl := l.symm.trans h
  obtain rfl := Option.some.inj (read.symm.trans read')
  obtain rfl := (t.name_injective mark (valid.unique _ _ read)) (ux.trans ux'.symm)
  rfl

private def collect {A : Type*} (t : Tree n I ℝ) (loc : Site (t.erase mark) → A)
    (acc : List (Fin n × A)) : List (Fin n × A) :=
  match t with
  | .leaf x => (x,loc (.vertex _)) :: acc
  | .join l _ r => collect l (fun x => loc (.left x)) (collect r (fun x => loc (.right x)) acc)

private theorem collect_exact {A : Type*} (t : Tree n I ℝ) (loc : Site (t.erase mark) → A)
    (acc : List (Fin n × A)) (x : Fin n) (a : A) :
    (x,a) ∈ collect t loc acc ↔ (∃ u, t.name mark u=x ∧ loc u=a) ∨ (x,a) ∈ acc := by
  induction t generalizing acc with
  | leaf z =>
    simp only [collect,List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl⟩ | h)
      · exact .inl ⟨.vertex _,rfl,rfl⟩
      · exact .inr h
    · rintro (⟨u,h,eq⟩ | h)
      · cases u; exact .inl ⟨h.symm,eq.symm⟩
      · exact .inr h
  | join l e r il ir =>
    rw [collect,il,ir]
    constructor
    · rintro (⟨u,h,eq⟩ | ⟨u,h,eq⟩ | h)
      · exact .inl ⟨.left u,h,eq⟩
      · exact .inl ⟨.right u,h,eq⟩
      · exact .inr h
    · rintro (⟨u,h,eq⟩ | h)
      · cases u with
        | left u => exact .inl ⟨u,h,eq⟩
        | right u => exact .inr (.inl ⟨u,h,eq⟩)
      · exact .inr (.inr h)

private def atRoot (state : State n I ℝ) (r : Fin n) (tail : List (Fin n × Location (family state))) :=
  match read : state.trees.get r with
  | none => tail
  | some t => collect t (embed state r t read) tail

def entries (state : State n I ℝ) := (List.finRange n).foldr (atRoot state) []

theorem entries_exact (state : State n I ℝ) (x : Fin n) (a : Location (family state)) :
    (x,a) ∈ entries state ↔ Names state x a := by
  have scan (ids : List (Fin n)) : (x,a) ∈ ids.foldr (atRoot state) [] ↔
      ∃ r ∈ ids, ∃ (t : Tree n I ℝ) (read : state.trees.get r=some t) (u : Site (t.erase mark)),
        t.name mark u=x ∧ a=embed state r t read u := by
    induction ids with
    | nil => simp
    | cons r ids ih =>
      rw [List.foldr_cons]
      cases read : state.trees.get r with
      | none =>
        rw [show atRoot state r _=ids.foldr (atRoot state) [] by unfold atRoot; split <;> simp_all,ih]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨j,mem,w⟩; exact ⟨j,.inr mem,w⟩
        · rintro ⟨j,rfl | mem,t,rd,u,name,place⟩
          · simp [read] at rd
          · exact ⟨j,mem,t,rd,u,name,place⟩
      | some t =>
        rw [show atRoot state r _=collect t (embed state r t read) (ids.foldr (atRoot state) []) by
          unfold atRoot
          split
          next noneEq => simp [read] at noneEq
          next other someEq =>
            obtain rfl := Option.some.inj (someEq.symm.trans read)
            rfl,
          collect_exact,ih]
        simp only [List.mem_cons]
        constructor
        · rintro (⟨u,name,place⟩ | ⟨j,mem,w⟩)
          · exact ⟨r,.inl rfl,t,read,u,name,place.symm⟩
          · exact ⟨j,.inr mem,w⟩
        · rintro ⟨j,rfl | mem,t',rd,u,name,place⟩
          · obtain rfl := Option.some.inj (read.symm.trans rd)
            exact .inl ⟨u,name,place.symm⟩
          · exact .inr ⟨j,mem,t',rd,u,name,place⟩
  simpa only [entries,Names,List.mem_finRange,true_and,exists_prop] using scan (List.finRange n)

private def outside (state : State n I ℝ) : Location (family state) :=
  ⟨n,(show family state n = .vertex false by simp [family]).symm ▸ Site.vertex false⟩

private def write {F : Nat → MarkTree.Tree ℝ} (xs : Vector (Location F) n) (e : Fin n × Location F) :=
  xs.set e.1.val e.2 e.1.isLt

def table (state : State n I ℝ) : Vector (Location (family state)) n :=
  (entries state).foldl write (Vector.replicate n (outside state))

theorem table_named (state : State n I ℝ) (valid : NativeMergeHierarchy.Valid state) (x : Fin n) :
    Names state x ((table state).get x) := by
  obtain ⟨t,read,mem⟩ := (valid.cells _ x).2 rfl
  obtain ⟨u,eq⟩ := t.name_surj mark mem
  have present : ∃ a, (x,a) ∈ entries state :=
    ⟨embed state _ t read u,(entries_exact state x _).2 ⟨_,t,read,u,eq,rfl⟩⟩
  have fold (es : List (Fin n × Location (family state))) (xs : Vector (Location (family state)) n)
      (all : ∀ e ∈ es, Names state e.1 e.2) (start : (∃ a, (x,a)∈es) ∨ Names state x (xs.get x)) :
      Names state x ((es.foldl write xs).get x) := by
    induction es generalizing xs with
    | nil => simpa only [List.not_mem_nil,exists_false,false_or,List.foldl_nil] using start
    | cons e es ih =>
      apply ih (write xs e) (fun e h => all _ (List.mem_cons_of_mem _ h))
      have readAt : (write xs e).get x = if e.1=x then e.2 else xs.get x := by
        change (xs.set e.1.val e.2 e.1.isLt)[x.val] = _
        rw [Vector.getElem_set]
        simp only [Fin.val_inj]
        rfl
      by_cases here : e.1=x
      · exact .inr (by rw [readAt,ite_eq_left here,← here]; exact all e List.mem_cons_self)
      · rw [readAt,ite_eq_right here]
        rcases start with ⟨a,mem⟩ | h
        · rcases List.mem_cons.mp mem with first | later
          · exact (here (congrArg Prod.fst first).symm).elim
          · exact .inl ⟨a,later⟩
        · exact .inr h
  exact fold _ _ (fun e mem => (entries_exact state e.1 e.2).1 mem) (.inl present)

theorem get_embed (state : State n I ℝ) (valid : NativeMergeHierarchy.Valid state)
    (r : Fin n) (t : Tree n I ℝ) (read : state.trees.get r=some t) (u : Site (t.erase mark)) :
    (table state).get (t.name mark u)=embed state r t read u :=
  (table_named state valid _).unique valid ⟨r,t,read,u,rfl,rfl⟩

theorem table_injective (state : State n I ℝ) (valid : NativeMergeHierarchy.Valid state) :
    Function.Injective (table state).get := by
  intro x y same
  obtain ⟨r,t,rt,u,ux,ax⟩ := table_named state valid x
  obtain ⟨j,l,jl,v,vy,ay⟩ := table_named state valid y
  have placed := (ax.symm.trans same).trans ay
  obtain rfl := Fin.ext (congrArg Location.tree placed : r.val=j.val)
  obtain rfl := Option.some.inj (rt.symm.trans jl)
  have identical : u=v := by
    have inj {l r : MarkTree.Tree ℝ} (h : l=r) (u v : Site l) (same : (h ▸ u : Site r) = (h ▸ v)) : u=v := by
      cases h
      exact same
    exact inj (family_read state r t rt).symm u v (eq_of_heq (Location.mk.inj placed).2)
  exact (ux.symm.trans (congrArg (t.name mark) identical)).trans vy

private theorem below (t : Tree n I ℝ) (fee : ℝ) (small : ∀ e∈t.links, e.height≤fee) :
    OrderedCuts.Below fee (t.erase mark) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨small e List.mem_cons_self,il (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_left _ mem))),
      ir (fun f mem => small f (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))⟩

private theorem hierarchy (t : Tree n I ℝ) (ordered : t.Ordered) :
    OrderedCuts.Hierarchy (t.erase mark) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    obtain ⟨lo,ro,fees⟩ := ordered
    exact ⟨below l _ (fun f mem => fees f (List.mem_append_left _ mem)),
      below r _ (fun f mem => fees f (List.mem_append_right _ mem)),il lo,ir ro⟩

theorem family_ordered (ls : List (Link n I ℝ)) (sorted : ls.Pairwise (fun u v => u.height≤v.height)) (r : Nat) :
    OrderedCuts.Hierarchy (family (NativeMergeHierarchy.build ls) r) := by
  unfold family
  split
  · rename_i h
    cases read : (NativeMergeHierarchy.build ls).trees.get ⟨r,h⟩ with
    | none => trivial
    | some t => exact hierarchy t ((NativeMergeHierarchy.build_history ls sorted).ordered _ _ read)
  · trivial

private theorem cut_sites (t : Tree n I ℝ) (ordered : t.Ordered) (fee : ℝ) {x y : Fin n}
    (cut : t.Cut (· ≤ fee) x y) :
    ∃ u v, t.name mark u=x ∧ t.name mark v=y ∧ OrderedCuts.permits fee u v := by
  induction t with
  | leaf z =>
    exact ⟨.vertex _,.vertex _,cut.1.symm,cut.2.symm,trivial⟩
  | join l e r il ir =>
    obtain ⟨lo,ro,small⟩ := ordered
    rcases cut with left | right | ⟨cheap,xin,yin⟩
    · obtain ⟨u,v,a,b,h⟩ := il lo left
      exact ⟨.left u,.left v,a,b,h⟩
    · obtain ⟨u,v,a,b,h⟩ := ir ro right
      exact ⟨.right u,.right v,a,b,h⟩
    · let t := Tree.join l e r
      obtain ⟨u,a⟩ := t.name_surj mark xin
      obtain ⟨v,b⟩ := t.name_surj mark yin
      have all : ∀ f∈t.links, f.height≤fee := by
        intro f mem
        rcases List.mem_cons.1 mem with rfl | old
        · exact cheap
        · exact (small f old).trans cheap
      exact ⟨u,v,a,b,OrderedCuts.permits_below (below t fee all) u v⟩

private theorem embed_test (state : State n I ℝ) (r : Fin n) (t : Tree n I ℝ)
    (read : state.trees.get r=some t) {fee : ℝ} {u v : Site (t.erase mark)} (legal : OrderedCuts.permits fee u v) :
    NativeOldRegistration.test fee (embed state r t read u) (embed state r t read v) = true := by
  have cast_test {l r : MarkTree.Tree ℝ} (h : l=r) (a b : Site l) :
      NativeOldRegistration.localTest fee (h ▸ a) (h ▸ b) = NativeOldRegistration.localTest fee a b := by cases h; rfl
  unfold NativeOldRegistration.test
  rw [dite_eq_left (show (embed state r t read u).tree = (embed state r t read v).tree from rfl)]
  exact (cast_test (family_read state r t read).symm u v).trans ((NativeOldRegistration.localTest_exact fee u v).2 legal)

/-- Component membership fixes the actual root identifier of the two DFS
entries, including for a cut which accepts every height. -/
theorem same_root (ls : List (Link n I ℝ)) (sorted : ls.Pairwise (fun u v => u.height≤v.height))
    (allow : ℝ → Prop) (down : ∀ {a b}, a≤b → allow b → allow a)
    {x y : Fin n} (path : Bottleneck.Path (NativeMergeHierarchy.Arc ls allow) x y) :
    let s := NativeMergeHierarchy.build ls
    ((table s).get x).tree = ((table s).get y).tree := by
  let state := NativeMergeHierarchy.build ls
  let valid := NativeMergeHierarchy.build_valid ls
  obtain ⟨r,t,read,cut⟩ := (NativeMergeHierarchy.build_exact ls sorted allow down x y).2 path
  obtain ⟨xin,yin⟩ := t.cut_inside allow cut
  obtain ⟨u,ux⟩ := t.name_surj mark xin
  obtain ⟨v,vy⟩ := t.name_surj mark yin
  change ((table state).get x).tree=((table state).get y).tree
  rw [← ux,← vy,get_embed state valid r t read u,get_embed state valid r t read v]
  rfl

/-- A threshold path in the named forest gives literal old permission for
the two slots found by the DFS, including at an attained equal threshold. -/
theorem paid (ls : List (Link n I ℝ)) (sorted : ls.Pairwise (fun u v => u.height≤v.height))
    {x y : Fin n} {fee : ℝ} (path : Bottleneck.Path (NativeMergeHierarchy.Arc ls (· ≤ fee)) x y) :
    let out := NativeMergeHierarchy.build ls
    NativeOldRegistration.test fee ((table out).get x) ((table out).get y) = true := by
  let state := NativeMergeHierarchy.build ls
  obtain ⟨r,t,read,cut⟩ := (NativeMergeHierarchy.inclusive_exact ls sorted fee x y).2 path
  have valid := NativeMergeHierarchy.build_valid ls
  have ordered := (NativeMergeHierarchy.build_history ls sorted).ordered _ _ read
  obtain ⟨u,v,ux,vy,legal⟩ := cut_sites t ordered fee cut
  have lx := (table_named state valid x).unique valid (show Names state x (embed state r t read u) from ⟨_,_,read,u,ux,rfl⟩)
  have ly := (table_named state valid y).unique valid (show Names state y (embed state r t read v) from ⟨_,_,read,v,vy,rfl⟩)
  change NativeOldRegistration.test fee ((table state).get x) ((table state).get y) = true
  rw [lx,ly]
  exact embed_test state r t read legal

end UndirectedSSSP.NativeBaseCuts
