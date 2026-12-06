import NativeSoftBodyClockTrail
import NativeCappedRouteCuts

/-! An observed off-route face comes from the parent window, a closed
permanent cap, or an ordinary grid boundary of a shared packet. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyScopedBoundary
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyPacketLifetime (Stamp)
open NativeSoftBodyPacketAncestry (signs)
open NativeClockMachine (Frame Parent)
open NativeCuts (Cut)
open NativeSchedule (lowerCut meet)
open NativeAlignment (OnGrid)
open NativeColdTerminal (Route)
open NativeCappedShape (embed)
open NativeColdGeometry (View)
open NativeSoftBodyFusedProgram (Bridge)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Source (lookup : Nat → Option Row) (a b : List (Nat×ℝ)) (lo : ℝ) (hi c : Cut ℝ) :=
  c=lowerCut lo ∨ c=hi ∨ ∃i w m,(i,w)∈a ∧ (i,w)∈b ∧ lookup i=some (w,m) ∧
    (c=⟨m.cap,true⟩ ∨ c=lowerCut c.endpoint ∧ OnGrid m.origin w c.endpoint)

private theorem choice (a b : Cut ℝ) : meet a b=a ∨ meet a b=b := by
  obtain ⟨x,l⟩ := a;obtain ⟨y,r⟩ := b
  by_cases left : x<y
  · exact .inl (by simp [meet,left])
  by_cases right : y<x
  · exact .inr (by simp [meet,left,right])
  obtain rfl : x=y := le_antisymm (le_of_not_gt right) (le_of_not_gt left)
  cases l <;> cases r <;> simp [meet]

theorem faces (f : Frame w) (nom : OnGrid m.origin w f.nominal) (cap : f.cap=m.cap)
    (posted : lookup i=some (w,m)) (inA : (i,w)∈a) (inB : (i,w)∈b) :
    Source lookup a b f.lo f.hi (lowerCut f.slice.lower) ∧ Source lookup a b f.lo f.hi f.slice.rightCut := by
  have grid (x : ℝ) (on : OnGrid m.origin w x) : Source lookup a b f.lo f.hi (lowerCut x) :=
    .inr (.inr ⟨i,w,m,inA,inB,posted,.inr ⟨rfl,on⟩⟩)
  constructor
  · change Source _ _ _ _ _ (lowerCut (max (f.nominal+0*w) f.lo))
    rw [zero_mul,add_zero];rcases le_total f.lo f.nominal with raw|clip
    · rw [max_eq_left raw];exact grid _ nom
    · exact .inl (congrArg lowerCut (max_eq_right clip))
  · change Source _ _ _ _ _ (meet (lowerCut (f.nominal+0*w+w)) (meet f.hi ⟨f.cap,true⟩))
    rw [zero_mul,add_zero]
    rcases choice (lowerCut (f.nominal+w)) (meet f.hi ⟨f.cap,true⟩) with nominal|parent
    · rw [nominal];exact grid _ (NativeCappedClockRegular.successor nom)
    · rw [parent]
      rcases choice f.hi ⟨f.cap,true⟩ with inherited|capped
      · exact .inr (.inl inherited)
      · exact .inr (.inr ⟨i,w,m,inA,inB,posted,.inl (capped.trans (congrArg (fun z => (⟨z,true⟩ : Cut ℝ)) cap))⟩)

theorem lift {id parent : Nat} {v : View A tag t} {head : NativeColdFrontier.Head A u} {r : Route w t u}
    (bridge : Bridge v head r id parent) (home : ∀x : Site t,(id,w)∈(signs v x).1)
    (f : Frame w) (x : Site u) (cuts : Site u → Cut ℝ)
    (child : ∀y,Source lookup (signs (head.view (p:=some w)) x).1 (signs (head.view (p:=some w)) y).1
      f.slice.lower f.slice.rightCut (cuts y))
    {m : Stamp} (posted : lookup id=some (w,m)) (on : OnGrid m.origin w f.nominal) (cap : f.cap=m.cap) :
    ∀y,Source lookup (signs v (embed r x)).1 (signs v y).1 f.lo f.hi (NativeCappedRouteCuts.lift f r cuts y) := by
  intro y
  obtain ⟨left,right⟩ := faces f on cap posted (home (embed r x)) (home y)
  rcases NativeCappedRouteCuts.location f r cuts y with ⟨z,rfl⟩|⟨_,eq⟩|⟨_,eq⟩
  · rw [NativeCappedRouteCuts.local_]
    rcases child z with eq|eq|⟨j,u,m,hx,hy,found,mode⟩
    · exact eq ▸ left
    · exact eq ▸ right
    · refine .inr (.inr ⟨j,u,m,?_,?_,found,mode⟩)
      · rw [bridge.ancestry];exact List.mem_cons_of_mem _ hx
      · rw [bridge.ancestry];exact List.mem_cons_of_mem _ hy
  · exact eq ▸ right
  · exact eq ▸ left

end UndirectedSSSP.NativeSoftBodyScopedBoundary
