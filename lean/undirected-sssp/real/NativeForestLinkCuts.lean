import NativeCutComponents
import NativePreQueries

/-! Replaying the original bridge list of an ordered certificate forest
using integer buckets recovers all of its strict cuts. Each bridge joins
its true two descendant leaves. The statement is insensitive to the
union/find tie order chosen inside an equal-unit component. -/

namespace UndirectedSSSP.NativeForestLinkCuts
open NativeMergeHierarchy (Tree Link Arc)
open Bottleneck (Path)
variable {n : Nat} {I : Type*}

def Rel (ts : List (Tree n I Nat)) (h : Nat) (x y : Fin n) :=
  ∃t∈ts,t.Cut (·<h) x y

theorem self (t : Tree n I Nat) (h : Nat) (x : Fin n) (seen : x∈t.leaves) : t.Cut (·<h) x x := by
  induction t with
  | leaf z => exact ⟨List.mem_singleton.mp seen,List.mem_singleton.mp seen⟩
  | join l e r il ir =>
    rcases List.mem_append.mp seen with left|right
    · exact .inl (il left)
    · exact .inr (.inl (ir right))

theorem trans (ts : List (Tree n I Nat)) (unique : (ts.flatMap Tree.leaves).Nodup) (h : Nat) {x y z : Fin n}
    (xy : Rel ts h x y) (yz : Rel ts h y z) : Rel ts h x z := by
  obtain ⟨c,mem,atX,atY⟩ := (NativeCutComponents.relation ts h x y).mpr xy
  have atZ := (NativeCutComponents.component ts unique h c mem y atY z).mp yz
  exact (NativeCutComponents.relation ts h x z).mp ⟨c,mem,atX,atZ⟩

theorem bridge (t : Tree n I Nat) (joined : t.Joined) (h : Nat) (e : Link n I Nat) (seen : e∈t.links) (low : e.height<h) :
    t.Cut (·<h) e.tail e.head := by
  induction t with
  | leaf x => contradiction
  | join l f r il ir =>
    rcases List.mem_cons.mp seen with rfl|rest
    · exact .inr (.inr ⟨low,List.mem_append_left _ joined.1,List.mem_append_right _ joined.2.1⟩)
    · rcases List.mem_append.mp rest with left|right
      · exact .inl (il joined.2.2.1 left)
      · exact .inr (.inl (ir joined.2.2.2 right))

theorem arc (ts : List (Tree n I Nat)) (joined : ∀t∈ts,t.Joined) (h : Nat) {x y:Fin n}
    (step : Arc (ts.flatMap Tree.links) (·<h) x y) : Rel ts h x y := by
  obtain ⟨e,where_,low,ends⟩ := step
  obtain ⟨t,mem,seen⟩ := List.mem_flatMap.mp where_
  have move := bridge t (joined t mem) h e seen low
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨t,mem,move⟩
  · exact ⟨t,mem,NativePreQueries.reverse t _ _ _ move⟩

theorem global (ts : List (Tree n I Nat)) (joined : ∀t∈ts,t.Joined)
    (names : (ts.flatMap Tree.leaves).Perm (List.finRange n)) (h : Nat) {x y : Fin n}
    (path : Path (Arc (ts.flatMap Tree.links) (·<h)) x y) : Rel ts h x y := by
  have unique := names.nodup_iff.mpr (List.nodup_finRange n)
  induction path with
  | nil x =>
    obtain ⟨t,mem,found⟩ := List.mem_flatMap.mp (names.mem_iff.mpr (List.mem_finRange x))
    exact ⟨t,mem,self t h x found⟩
  | cons step _ ih => exact trans ts unique h (arc ts joined h step) ih

theorem map_arc {es fs : List (Link n I Nat)} (sub : es⊆fs) (h : Nat) {x y : Fin n}
    (edge : Arc es (·<h) x y) : Arc fs (·<h) x y := by
  obtain ⟨e,mem,fee,ends⟩ := edge
  exact ⟨e,sub mem,fee,ends⟩

theorem connect (t : Tree n I Nat) (joined : t.Joined) (h : Nat) (small : ∀e∈t.links,e.height<h)
    (x y : Fin n) (left : x∈t.leaves) (right : y∈t.leaves) : Path (Arc t.links (·<h)) x y := by
  induction t generalizing x y with
  | leaf u =>
    have eq := (List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm
    exact eq ▸ .nil x
  | join l e r il ir =>
    let whole := (Tree.join l e r).links
    have belowL : l.links⊆whole := fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have belowR : r.links⊆whole := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have goL (x y : Fin n) (a : x∈l.leaves) (b : y∈l.leaves) : Path (Arc whole (·<h)) x y :=
      Path.mono (fun e => map_arc belowL h e) (il joined.2.2.1 (fun f mem => small f (belowL mem)) x y a b)
    have goR (x y : Fin n) (a : x∈r.leaves) (b : y∈r.leaves) : Path (Arc whole (·<h)) x y :=
      Path.mono (fun e => map_arc belowR h e) (ir joined.2.2.2 (fun f mem => small f (belowR mem)) x y a b)
    have mid : Arc whole (·<h) e.tail e.head := ⟨e,List.mem_cons_self,small e List.mem_cons_self,.inl ⟨rfl,rfl⟩⟩
    rcases List.mem_append.mp left with lx|rx <;> rcases List.mem_append.mp right with ly|ry
    · exact goL _ _ lx ly
    · exact (goL _ _ lx joined.1).append (.cons mid (goR _ _ joined.2.1 ry))
    · exact (goR _ _ rx joined.2.1).append (.cons mid.symm (goL _ _ joined.1 ly))
    · exact goR _ _ rx ry

theorem path (t : Tree n I Nat) (joined : t.Joined) (ordered : t.Ordered) (h : Nat) (x y : Fin n)
    (together : t.Cut (·<h) x y) : Path (Arc t.links (·<h)) x y := by
  induction t with
  | leaf a => obtain ⟨rfl,rfl⟩ := together;exact .nil _
  | join l e r il ir =>
    rcases together with left | right | ⟨admit,lx,ly⟩
    · exact Path.mono (fun e => map_arc (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)) h e)
        (il joined.2.2.1 ordered.1 left)
    · exact Path.mono (fun e => map_arc (fun _ mem => List.mem_cons_of_mem _ (List.mem_append_right _ mem)) h e)
        (ir joined.2.2.2 ordered.2.1 right)
    · apply connect _ joined h _ x y lx ly
      rintro f seen
      rcases List.mem_cons.mp seen with rfl | below
      · exact admit
      · exact (ordered.2.2 f below).trans_lt admit

theorem exact (ts : List (Tree n I Nat)) (joined : ∀t∈ts,t.Joined) (ordered : ∀t∈ts,t.Ordered)
    (names : (ts.flatMap Tree.leaves).Perm (List.finRange n)) (h : Nat) (x y : Fin n) :
    Path (Arc (ts.flatMap Tree.links) (·<h)) x y ↔ Rel ts h x y := by
  refine ⟨global ts joined names h,?_⟩
  rintro ⟨t,mem,connected⟩
  exact Path.mono (fun edge => map_arc (fun e seen => List.mem_flatMap.mpr ⟨t,mem,seen⟩) h edge)
    (path t (joined t mem) (ordered t mem) h x y connected)

end UndirectedSSSP.NativeForestLinkCuts
