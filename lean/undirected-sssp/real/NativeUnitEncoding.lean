import NativeUnitLabels
import NativeIntegerMerge

/-! Share the unit array across every physical root. The retained
integer-key forest has the same true bridge endpoints, IDs and leaves.
Looking up any assigned key returns the original clock unit at that
join, including a key inherited across equal-unit binary connectors. -/

noncomputable section
set_option maxHeartbeats 1100000
namespace UndirectedSSSP.NativeUnitEncoding
open NativeMergeHierarchy (Tree Link)
open NativeUnitLabels (Tag post assign owner Valid Extends)
variable {n : Nat} {I : Type*}

inductive Prices (values : Array ℝ) : Tree n I ℝ → Tree n I Nat → Prop where
  | leaf (x : Fin n) : Prices values (.leaf x) (.leaf x)
  | join {l r L R} (e : Link n I ℝ) (slot : Nat) (read : values[slot]?=some e.height) :
      Prices values l L → Prices values r R →
      Prices values (.join l e r) (.join L ⟨e.tail,e.head,e.id,slot⟩ R)

theorem Prices.later {a b : Array ℝ} {t : Tree n I ℝ} {u : Tree n I Nat}
    (ref : Prices a t u) (grows : Extends a b) : Prices b t u := by
  induction ref with
  | leaf x => exact .leaf _
  | join e slot read _ _ il ir =>
    have room := (Array.getElem?_eq_some_iff.mp read).1
    exact .join e slot ((grows.2 slot room).trans read) il ir

theorem Prices.leaves {a : Array ℝ} {t : Tree n I ℝ} {u : Tree n I Nat} (ref : Prices a t u) :
    u.leaves=t.leaves := by
  induction ref with | leaf => rfl | join _ _ _ _ _ il ir => simp [Tree.leaves,il,ir]

theorem Prices.joined {a : Array ℝ} {t : Tree n I ℝ} {u : Tree n I Nat} (ref : Prices a t u) (old : t.Joined) : u.Joined := by
  induction ref with
  | leaf => trivial
  | join e slot read L R il ir =>
    exact ⟨L.leaves.symm ▸ old.1,R.leaves.symm ▸ old.2.1,il old.2.2.1,ir old.2.2.2⟩

theorem Prices.in_bounds {a : Array ℝ} {t : Tree n I ℝ} {u : Tree n I Nat} (ref : Prices a t u)
    (e : Link n I Nat) (seen : e∈u.links) : e.height<a.size := by
  induction ref with
  | leaf => contradiction
  | join f slot read _ _ il ir =>
    rcases List.mem_cons.mp seen with rfl | rest
    · exact (Array.getElem?_eq_some_iff.mp read).1
    · exact (List.mem_append.mp rest).elim il ir

def strip : Tree n I Tag→Tree n I ℝ
  | .leaf x => .leaf x
  | .join l e r => .join (strip l) ⟨e.tail,e.head,e.id,e.height.unit⟩ (strip r)

theorem strip_post (t : Tree n I ℝ) (a : Array ℝ) : strip (post t a).tree=t := by
  induction t generalizing a with
  | leaf => rfl
  | join l e r il ir => simp [post,strip,il,ir]

theorem assigned (t : Tree n I Tag) (values : Array ℝ) (valid : Valid values t) (p : Option Tag)
    (prior : ∀v,p=some v → values[v.slot]?=some v.unit) : Prices values (strip t) (assign t p) := by
  induction t generalizing p with
  | leaf => exact .leaf _
  | join l e r il ir =>
    let held := owner p e.height
    have hit : values[held.slot]?=some e.height.unit := by
      cases p with
      | none => exact valid e List.mem_cons_self
      | some a =>
        by_cases eq : a.unit=e.height.unit
        · simpa [held,owner,eq] using (prior a rfl).trans (congrArg some eq)
        · simpa [held,owner,eq] using valid e List.mem_cons_self
    have onward : ∀v,some held=some v → values[v.slot]?=some v.unit := by
      rintro u eq
      obtain rfl := Option.some.inj eq
      rw [NativeUnitLabels.value]
      exact hit
    exact .join _ held.slot hit
      (il (fun _ mem => valid _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))) _ onward)
      (ir (fun _ mem => valid _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem))) _ onward)

def encode (t : Tree n I ℝ) (a : Array ℝ) :=
  let numbered := post t a
  (assign numbered.tree none,numbered.values)

theorem exact (t : Tree n I ℝ) (a : Array ℝ) : Prices (encode t a).2 t (encode t a).1 ∧
    (encode t a).1.Ordered ∧ Extends a (encode t a).2 := by
  obtain ⟨ext,valid,_,good⟩ := NativeUnitLabels.built t a
  refine ⟨?_,(NativeUnitLabels.ordered _ good none (by simp [NativeUnitLabels.Above])).1,ext⟩
  have synced := assigned (post t a).tree (post t a).values valid none (by simp)
  rw [strip_post t a] at synced
  exact synced

def forest : List (Tree n I ℝ)→Array ℝ→List (Tree n I Nat) × Array ℝ
  | [],values => ([],values)
  | t::ts,values =>
    let (u,current) := encode t values
    let (us,final_) := forest ts current
    (u::us,final_)

theorem forest_exact (ts : List (Tree n I ℝ)) (a : Array ℝ) :
    ts.Forall₂ (Prices (forest ts a).2) (forest ts a).1 ∧
      (∀u∈(forest ts a).1,u.Ordered) ∧ Extends a (forest ts a).2 := by
  induction ts generalizing a with
  | nil => exact ⟨.nil,by simp [forest],⟨le_rfl,fun _ _ => rfl⟩⟩
  | cons t ts ih =>
    let u := encode t a
    let rest := forest ts u.2
    obtain ⟨same,ordered,ext⟩ := exact t a
    obtain ⟨relation,sorted,growth⟩ := ih u.2
    refine ⟨.cons (same.later growth) relation,?_,ext.comp growth⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl | yes
    · exact ordered
    · exact sorted z yes

theorem forest_volume (ts : List (Tree n I ℝ)) (a : Array ℝ) :
    (forest ts a).2.size=a.size+(ts.map (fun t => t.links.length)).sum := by
  induction ts generalizing a with
  | nil => simp [forest]
  | cons t ts ih => simp [forest,encode,ih,NativeUnitLabels.slots,Nat.add_assoc]

end UndirectedSSSP.NativeUnitEncoding
