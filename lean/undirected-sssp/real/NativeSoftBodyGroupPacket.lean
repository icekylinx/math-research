import NativeSoftBodyPacketPrefix
import NativeSoftBodyFusedRoster

/-! The clock chain at a hanging branch covers every common packet of an
inside and an outside site. Its real heavy-path depth determines membership. -/
namespace UndirectedSSSP.NativeSoftBodyGroupPacket
open NativeColdRegistration (Valid)
open NativeColdGeometry (View)
open NativeSoftBodyPacketAncestry (packets)
open NativeSoftBodyPacketPrefix (Sorted)
open NativeGroupCuts (Group)
open NativeClockBlueprint (size)
open MarkTree (Site)

def Inside : {g : MarkTree.Tree ℝ} → Group g → Site g → Prop
  | _,.first,_ | _,.last,_ => True
  | _,.left a,.left x | _,.right a,.right x => Inside a x
  | _,.left _,.right _ | _,.right _,.left _ => False

def chain : {tag : Option ℝ}→{t : MarkTree.Tree ℝ}→View A tag t→Group t→List Nat
  | _,_,.quiet _,_ => []
  | _,_,.clock _ _ _ id _ _ _,.first | _,_,.clock _ _ _ id _ _ _,.last => [id]
  | _,_,.clock _ _ _ id _ l _,.left a => id::chain l a
  | _,_,.clock _ _ _ id _ _ r,.right a => id::chain r a
  | _,_,.share ..,.first | _,_,.share ..,.last => []
  | _,_,.share _ _ _ l _,.left a => chain l a
  | _,_,.share _ _ _ _ r,.right a => chain r a

structure Path (p : X→List Nat) (area : X→Prop) (ids : List Nat) : Prop where
  inside : ∀x,area x→∀i∈ids,i∈p x
  common : ∀x y,¬area x→area y→∀i,i∈p x→i∈p y→i∈ids

private theorem prepend {p : X→List Nat} {area} {ids} (h : Path p area ids) (n : Nat) :
    Path (fun x => n::p x) area (n::ids) := by
  constructor
  · intro x yes i member
    rcases List.mem_cons.mp member with rfl|mem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.inside x yes i mem)
  · intro x y no yes i one two
    rcases List.mem_cons.mp one with rfl|inX
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp two with rfl|inY
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.common x y no yes i inX inY)

private def fork (f : Site l→β) (g : Site r→β) : Site (.join l w r)→β
  | .left x => f x
  | .right x => g x

private theorem inside_left {l r : MarkTree.Tree ℝ} {w : ℝ} (a : Group l) :
    Inside (a.left (r:=r) (w:=w))=fork (Inside a) (fun _ => False) := by funext x;cases x <;> rfl

private theorem inside_right {l r : MarkTree.Tree ℝ} {w : ℝ} (a : Group r) :
    Inside (a.right (l:=l) (w:=w))=fork (fun _ => False) (Inside a) := by funext x;cases x <;> rfl

private theorem left {f : Site l→List Nat} {g : Site r→List Nat} (a : Sorted f lo m) (b : Sorted g m hi)
    (sub : Path f area ids) : Path (fork (w:=w) f g) (fork area (fun _ => False)) ids := by
  constructor
  · intro x yes;cases x with
    | left x => exact sub.inside x yes
    | right => exact False.elim yes
  · intro x y no yes i one two
    cases y with
    | right => exact False.elim yes
    | left y =>
      cases x with
      | left x => exact sub.common x y no yes i one two
      | right x => exact False.elim (not_le_of_gt (a.bound y i two).2 (b.bound x i one).1)

private theorem right {f : Site l→List Nat} {g : Site r→List Nat} (a : Sorted f lo m) (b : Sorted g m hi)
    (sub : Path g area ids) : Path (fork (w:=w) f g) (fork (fun _ => False) area) ids := by
  constructor
  · intro x yes;cases x with
    | left => exact False.elim yes
    | right x => exact sub.inside x yes
  · intro x y no yes i one two
    cases y with
    | left => exact False.elim yes
    | right y =>
      cases x with
      | right x => exact sub.common x y no yes i one two
      | left x => exact False.elim (not_le_of_gt (a.bound x i one).2 (b.bound y i two).1)

private theorem whole (p : X→List Nat) : Path p (fun _ => True) [] :=
  ⟨by simp,fun _ _ no _ => False.elim (no trivial)⟩

theorem actual {read : Nat→Option A} {reserve : Nat→ℝ} (v : View A tag t) (id pos : Nat)
    (ok : Valid read reserve id pos v) (g : Group t) : Path (packets v) (Inside g) (chain v g) := by
  induction v generalizing id pos with
  | quiet => exact ⟨fun _ _ _ h => False.elim (List.not_mem_nil h),fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | real => cases g
  | @clock mode l r w pos_ rad num band a b il ir =>
    obtain rfl := ok.1
    have left_ := ok.2.2.2.2.1
    have right_ := ok.2.2.2.2.2
    have one := NativeSoftBodyPacketPrefix.actual a _ _ left_
    have two := NativeSoftBodyPacketPrefix.actual b _ _ right_
    have dots : packets (View.clock (p:=mode) _ pos_ rad num band a b)=
        fun x => num::fork (packets a) (packets b) x := by funext x;cases x <;> rfl
    rw [dots]
    cases g with
    | first | last => exact prepend (whole _) _
    | left child => rw [inside_left];exact prepend (left one two (il _ _ left_ child)) _
    | right child => rw [inside_right];exact prepend (right one two (ir _ _ right_ child)) _
  | @share l r w num band a b il ir =>
    have left_ := ok.2.2.1
    have right_ := ok.2.2.2
    have one := NativeSoftBodyPacketPrefix.actual a _ _ left_
    have two := NativeSoftBodyPacketPrefix.actual b _ _ right_
    have dots : packets (View.share _ num band a b)=fork (w:=w) (packets a) (packets b) := by funext x;cases x <;> rfl
    rw [dots]
    cases g with
    | first | last => exact whole _
    | left child => rw [inside_left];exact left one two (il _ _ left_ child)
    | right child => rw [inside_right];exact right one two (ir _ _ right_ child)

theorem lifted (v : NativeVirtualTree.View g) (a : Group v.tree) (x : Site v.tree) :
    Inside (NativeSoftBodyFusedRegions.lift v a) (v.site x) ↔ Inside a x := by
  induction v with
  | leaf => cases a
  | left v ih | right v ih => exact ih a x
  | fork l r il ir => cases a with
    | first | last => rfl
    | left a => cases x with
      | left x => exact il a x
      | right => rfl
    | right a => cases x with
      | left => rfl
      | right x => exact ir a x

theorem depth (p : NativeWarmPaths.Spine g) (i : Fin p.width) (x : Site g) :
    Inside (NativeSoftBodyFusedRoster.target p i).group x ↔ i.val<p.position x := by
  induction p with
  | leaf => exact Fin.elim0 i
  | left p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases x <;> change True ↔ 0<_+1 <;> simp
    · cases x with
      | left x => exact (ih j x).trans (by simp [NativeWarmPaths.Spine.position])
      | right x => change False ↔ j.val+1<1;simp
  | right p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases x <;> change True ↔ 0<_+1 <;> simp
    · cases x with
      | left x => change False ↔ j.val+1<1;simp
      | right x => exact (ih j x).trans (by simp [NativeWarmPaths.Spine.position])

end UndirectedSSSP.NativeSoftBodyGroupPacket
