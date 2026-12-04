import NativeForestLinkCuts

/-! Ordered merge replay does not require rounding every independent
component to a universal grid. An ordinal prefix may contain older,
more expensive unions in disjoint components. An invariant set at
each event separates these rows: every earlier edge preserves the
set, and every earlier edge inside it is affordable. This yields
monotone numerical heights along every actual retained branch. -/
namespace UndirectedSSSP.NativeSubatomIsolatedReplay
open NativeMergeHierarchy (Link Tree Arc)
open Bottleneck (Path)
variable {n : Nat} {I D : Type*} [LinearOrder D]

def priced (fee : Link n I Nat→D) : Tree n I Nat→Tree n I D
  | .leaf x => .leaf x
  | .join l e r => .join (priced fee l) ⟨e.tail,e.head,e.id,fee e⟩ (priced fee r)

omit [LinearOrder D] in
theorem links (fee : Link n I Nat→D) (t : Tree n I Nat) :
    (priced fee t).links=t.links.map (fun e => ⟨e.tail,e.head,e.id,fee e⟩) := by
  induction t with
  | leaf x => rfl
  | join l e r il ir => simp [priced,Tree.links,il,ir,List.map_append]

theorem tails (t : Tree n I Nat) (joined : t.Joined) (e : Link n I Nat) (mem : e∈t.links) : e.tail∈t.leaves := by
  induction t with
  | leaf => contradiction
  | join l f r il ir =>
    rcases List.mem_cons.mp mem with rfl|inside
    · exact List.mem_append_left _ joined.1
    · rcases List.mem_append.mp inside with x|y
      · exact List.mem_append_left _ (il joined.2.2.1 x)
      · exact List.mem_append_right _ (ir joined.2.2.2 y)

def Fence (fee : Link n I Nat→D) (inside : Fin n→Prop) (p q : Link n I Nat) : Prop :=
  (inside p.tail ↔ inside p.head) ∧ (inside p.tail → fee p≤fee q)

theorem travel (inside : Fin n→Prop) {xs : List (Link n I Nat)} {j : Nat}
    (closed : ∀p∈xs,p.height<j → (inside p.tail ↔ inside p.head)) {a b}
    (walk : Path (Arc xs (·<j)) a b) (source : inside a) : inside b := by
  induction walk with
  | nil => exact source
  | cons step _ ih =>
    obtain ⟨p,used,cheap,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
    · exact ih ((closed p used cheap).mp source)
    · exact ih ((closed p used cheap).mpr source)

theorem monotone (xs : List (Link n I Nat)) (fee : Link n I Nat→D)
    (fence : ∀q∈xs,∃inside : Fin n→Prop,inside q.tail ∧ ∀p∈xs,p.height≤q.height → Fence fee inside p q)
    (t : Tree n I Nat) (joined : t.Joined) (ordered : t.Ordered) (source : t.links⊆xs) :
    (priced fee t).Ordered := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    let top := Tree.join l e r
    have keepL : l.links⊆xs := fun f hf => source (List.mem_cons_of_mem e (List.mem_append_left _ hf))
    have keepR : r.links⊆xs := fun f hf => source (List.mem_cons_of_mem e (List.mem_append_right _ hf))
    refine ⟨il joined.2.2.1 ordered.1 keepL,ir joined.2.2.2 ordered.2.1 keepR,?_⟩
    intro v mem
    rw [links,links,←List.map_append] at mem
    obtain ⟨p,inP,rfl⟩ := List.mem_map.mp mem
    have origin : e∈xs := source List.mem_cons_self
    obtain ⟨inside,start,valid⟩ := fence e origin
    have all (x : Link n I Nat) (hx : x∈top.links) : x.height<e.height+1 := by
      rcases List.mem_cons.mp hx with rfl|inC
      · omega
      · exact Nat.lt_succ_of_le (ordered.2.2 x inC)
    have inTop : p∈top.links := List.mem_cons_of_mem _ inP
    have pass := NativeForestLinkCuts.connect top joined (e.height+1) all e.tail p.tail
      (List.mem_append_left _ joined.1) (tails top joined p inTop)
    have yes := travel inside (xs:=top.links) (j:=e.height+1)
      (fun f present h => (valid f (source present) (Nat.le_of_lt_succ h)).1) pass start
    exact (valid p (source inTop) (Nat.le_of_lt_succ (all p inTop))).2 yes

end UndirectedSSSP.NativeSubatomIsolatedReplay
