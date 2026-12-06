import NativeCappedShape
import NativeColdFrontier

/-! Packet ancestry, unit and physical terminal registration at each actual site. -/
namespace UndirectedSSSP.NativeSoftBodyPacketAncestry
open NativeColdGeometry (Tree View)
open NativeColdTerminal (Route)
open NativeColdFrontier (Child emit children)
open NativeCappedShape (embed)
open MarkTree (Site)

def signs : {tag : Option ℝ}→{t : Tree}→View A tag t→Site t→List (Nat×ℝ) × Bool
  | _,_,.quiet _,_ => ([],false)
  | _,_,.real ..,_ => ([],true)
  | _,_,.clock w _ _ id _ l _,.left x => ((id,w)::(signs l x).1,(signs l x).2)
  | _,_,.clock w _ _ id _ _ r,.right x => ((id,w)::(signs r x).1,(signs r x).2)
  | _,_,.share _ _ _ l _,.left x => signs l x
  | _,_,.share _ _ _ _ r,.right x => signs r x

def packets (v : View A tag t) (x : Site t) := (signs v x).1.map Prod.fst

private theorem emitted (v : View A (some w) t) (rt : Route w home t) (c : Child A w home)
    (seen : c∈emit v rt []) (x : Site c.tree) :
    ∃y,embed c.route x=embed rt y ∧ signs (c.head.view (p:=some w)) x=signs v y := by
  induction t with
  | vertex b =>
    cases v with
    | quiet => simp [emit] at seen
    | real => rw [emit] at seen;obtain rfl := List.mem_singleton.mp seen;exact ⟨x,rfl,rfl⟩
  | join l u r il ir =>
    cases v with
    | quiet => simp [emit] at seen
    | clock => rw [emit] at seen;obtain rfl := List.mem_singleton.mp seen;exact ⟨x,rfl,rfl⟩
    | share _ _ _ a b =>
      rw [emit,←List.nil_append (emit b (.right rt) []),NativeColdFrontier.suffix] at seen
      rcases List.mem_append.mp seen with left|right
      · obtain ⟨y,eq,p⟩ := il a (.left rt) left
        exact ⟨.left y,eq,p⟩
      · obtain ⟨y,eq,p⟩ := ir b (.right rt) right
        exact ⟨.right y,eq,p⟩

theorem direct (a : View A (some w) l) (b : View A (some w) r) (id : Nat) (pos : 0<w) (reserve : ℝ)
    (band : NativeColdGeometry.Segment) (c : Child A w (.join l w r)) (seen : c∈children a b) (x : Site c.tree) :
    signs (View.clock (p:=tag) w pos reserve id band a b) (embed c.route x)=
      ((id,w)::(signs (c.head.view (p:=some w)) x).1,(signs (c.head.view (p:=some w)) x).2) := by
  let rt : Route w (.join l w r) (.join l w r) := .here _
  change c∈emit a (.left rt) (emit b (.right rt) []) at seen
  rw [←List.nil_append (emit b (.right rt) []),NativeColdFrontier.suffix] at seen
  rcases List.mem_append.mp seen with left|right
  · obtain ⟨y,eq,ids⟩ := emitted a (.left rt) c left x
    rw [eq,ids];rfl
  · obtain ⟨y,eq,ids⟩ := emitted b (.right rt) c right x
    rw [eq,ids];rfl

end UndirectedSSSP.NativeSoftBodyPacketAncestry
