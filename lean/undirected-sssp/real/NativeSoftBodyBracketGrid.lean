import NativeSoftBodyGridTraversal
import NativeSoftBodyGroupOwner

/-! The chronological bracket rules out the initial floor, final root
cut and closed lifetime caps. Its remaining boundary is ordinary on
the permanent grid of the physical owner of the deeper branch. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyBracketGrid
open NativeColdGeometry (View)
open NativeGroupCuts (Group)
open NativeSoftBodyGroupPacket (Inside)
open NativeSoftBodyGroupOwner (owner)
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyPacketLifetime (Stamp)
open NativeSoftBodyPacketAncestry (signs packets)
open NativeSoftBodyObservedGrid (Seen)
open NativeAlignment (OnGrid)
open NativeSchedule (Reading lowerCut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {lookup : Nat → Option Row}

private theorem packet {id : Nat} {v : View A tag t} {r : Reading t}
    (s : Seen lookup base id v lo hi r) (hit : num∈packets v r.address) (known : lookup num=some (w,m)) :
    (num,w)∈(signs v r.address).1 ∧ m.origin≤r.event.key ∧ r.event.key≤m.cap := by
  obtain ⟨⟨id,width⟩,listed,rfl⟩ := List.mem_map.mp hit
  obtain ⟨value,one,start,end_⟩ := NativeSoftBodyClockTrail.read s.trail listed
  have eq := Option.some.inj (one.symm.trans known)
  cases eq;exact ⟨listed,start,end_⟩

theorem bracket (v : View A none t) (g : Group t) (numbered : NativeColdRegistration.Valid rd reserve 0 0 v)
    (a b c : Reading t) (early : Seen lookup none 0 v lo hi a) (mid : Seen lookup none 0 v lo hi b)
    (late : Seen lookup none 0 v lo hi c) (one : Inside g a.address) (off : ¬Inside g b.address) (two : Inside g c.address)
    (before : (b.cut a.address).Admits a.event.key) (after : ¬(b.cut a.address).Admits c.event.key) :
    let idx := owner v g 0
    let cut := b.cut a.address
    ∃m,lookup idx=some (NativeWarmHook.pitch g,m) ∧ cut=lowerCut cut.endpoint ∧ OnGrid m.origin (NativeWarmHook.pitch g) cut.endpoint ∧
      a.event.key<cut.endpoint ∧ cut.endpoint≤c.event.key := by
  let cut := b.cut a.address
  let idx := owner v g 0
  let pitch := NativeWarmHook.pitch g
  have own (r : Reading t) (s : Seen lookup none 0 v lo hi r) (ins : Inside g r.address) : (idx,pitch)∈(signs v r.address).1 :=
    (NativeSoftBodyGroupOwner.root v g r.address ins s.live).2
  have dest := own a early one
  obtain ⟨m,stored,start,_⟩ := NativeSoftBodyClockTrail.read early.trail dest
  obtain ⟨m',also,_,end_⟩ := NativeSoftBodyClockTrail.read late.trail (own c late two)
  obtain rfl := congrArg Prod.snd (Option.some.inj (also.symm.trans stored))
  have common := NativeSoftBodyGroupPacket.actual v 0 0 numbered g
  rcases mid.cuts a.address with floor|root|⟨src,w,stamp,inB,inA,read,mode⟩
  · rw [floor] at before
    exact False.elim (before early.during.1)
  · rw [root] at after;exact False.elim (after late.during.2)
  · have bm : src∈packets v b.address := List.mem_map.mpr ⟨_,inB,rfl⟩
    have am : src∈packets v a.address := List.mem_map.mpr ⟨_,inA,rfl⟩
    have group := common.common b.address a.address off one src bm am
    have later := common.inside c.address two src group
    have order := (NativeSoftBodyGroupOwner.upper v numbered (parent:=0) le_rfl g a.address one early.live).2 src group
    rcases mode with closed|⟨open_,aligned⟩
    · rw [closed] at after
      exact False.elim (after (packet late later read).2.2)
    · have first : (lowerCut cut.endpoint).Admits a.event.key := (congrArg (fun c : NativeCuts.Cut ℝ => c.Admits a.event.key) open_) ▸ before
      have low : a.event.key<cut.endpoint := lt_of_not_ge first
      have high : cut.endpoint≤c.event.key := le_of_not_gt (fun h => after (open_ ▸ not_le.mpr h))
      exact ⟨_,stored,open_,NativeSoftBodyClockTrail.transfer early.trail inA dest order read stored _
        aligned (start.trans low.le) (high.trans end_),low,high⟩

end UndirectedSSSP.NativeSoftBodyBracketGrid
