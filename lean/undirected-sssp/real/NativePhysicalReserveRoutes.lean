import NativePhysicalReserveAnchors

/-! Packed child routes retain their exact physical subtree, preorder
slot, leaf base and embedded sites in the one original reserve table. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativePhysicalReserveRoutes
open NativeCappedForest (ClockTree)
open NativeClockBlueprint (size)
open NativePhysicalReserveTable (subtree embed number)
open NativePhysicalReserveAnchors (offset)
open NativeColdTerminal (Route)
open NativeColdGeometry (View)
open NativeColdFrontier (Head Child emit children)
open NativeColdRegistration (Valid)
open AffordablePlacement (Container)
open OrderedCuts (rank)
open MarkTree (Site)

def append : {t : ClockTree}→(c : Container t)→Container (subtree c)→Container t
  | _,.here,d => d
  | _,.left c,d => .left (append c d)
  | _,.right c,d => .right (append c d)

theorem append_tree {t : ClockTree} (c : Container t) (d : Container (subtree c)) :
    subtree (append c d)=subtree d := by
  induction c with
  | here => rfl
  | left c ih => exact ih d
  | right c ih => exact ih d

theorem append_number {t : ClockTree} (c : Container t) (d : Container (subtree c)) :
    number (append c d)=number c+number d := by
  induction c with
  | @here tree => change Container tree at d;change number d=0+number d;omega
  | left c ih =>
    change Container (subtree c) at d
    change 1+number (append c d)=1+number c+number d
    rw [ih];omega
  | @right l w r c ih =>
    change Container (subtree c) at d
    change 1+size l+number (append c d)=1+size l+number c+number d
    rw [ih];omega

theorem append_offset {t : ClockTree} (c : Container t) (d : Container (subtree c)) :
    offset (append c d)=offset c+offset d := by
  induction c with
  | @here tree => change Container tree at d;change offset d=0+offset d;omega
  | left c ih => exact ih d
  | @right l w r c ih =>
    change Container (subtree c) at d
    change rank.lpack l+offset (append c d)=rank.lpack l+offset c+offset d
    rw [ih];omega

private theorem post {X Y Z Q : Type} {f : X→Z} {g : Y→Z} (domain : X=Y) (same : HEq f g) (q : Z→Q) :
    HEq (q ∘ f) (q ∘ g) := by cases domain;rw [eq_of_heq same]

theorem append_embed {t : ClockTree} (c : Container t) (d : Container (subtree c)) :
    HEq (embed (append c d)) (embed c ∘ embed d) := by
  induction c with
  | here => rfl
  | left c ih =>
    change Container (subtree c) at d
    exact post (congrArg Site (append_tree c d)) (ih d) Site.left
  | right c ih =>
    change Container (subtree c) at d
    exact post (congrArg Site (append_tree c d)) (ih d) Site.right

def descend : Route w t u→Container u→Container t
  | .here _,c => c
  | .left r,c => descend r (.left c)
  | .right r,c => descend r (.right c)

def nodes : Route w t u→Nat
  | .here _ => 0
  | .left r => nodes r+1
  | @Route.right _ l _ _ r => nodes r+1+size l

theorem descended_tree (r : Route w t u) (c : Container u) : subtree (descend r c)=subtree c := by
  induction r with
  | here => rfl
  | left r ih => exact ih (.left c)
  | right r ih => exact ih (.right c)

theorem descended_number (r : Route w t u) (c : Container u) : number (descend r c)=nodes r+number c := by
  induction r with
  | here => simp [descend,nodes]
  | left r ih => simp only [descend,ih,number,nodes];omega
  | right r ih => simp only [descend,ih,number,nodes];omega

theorem descended_offset (r : Route w t u) (c : Container u) :
    offset (descend r c)=NativeCappedPhysicalOrigins.offset r+offset c := by
  induction r with
  | here => simp [descend,NativeCappedPhysicalOrigins.offset]
  | left r ih => exact ih (.left c)
  | right r ih => simp only [descend,ih,offset,NativeCappedPhysicalOrigins.offset];omega

theorem descended_embed (r : Route w t u) (c : Container u) :
    HEq (embed (descend r c)) (NativeCappedShape.embed r ∘ embed c) := by
  induction r with
  | here => rfl
  | left r ih => exact ih (.left c)
  | right r ih => exact ih (.right c)

def original (c : Container t) (r : Route w (subtree c) u) : Container t :=
  append c (descend r .here)

theorem original_tree (c : Container t) (r : Route w (subtree c) u) : subtree (original c r)=u :=
  (append_tree c _).trans (descended_tree r .here)

theorem original_number (c : Container t) (r : Route w (subtree c) u) :
    number (original c r)=number c+nodes r := by simp [original,append_number,descended_number,number]

theorem original_offset (c : Container t) (r : Route w (subtree c) u) :
    offset (original c r)=offset c+NativeCappedPhysicalOrigins.offset r := by
  simp [original,append_offset,descended_offset,offset]

theorem original_embed (c : Container t) (r : Route w (subtree c) u) :
    HEq (embed (original c r)) (embed c ∘ NativeCappedShape.embed r) :=
  (append_embed c (descend r .here)).trans
    (post (congrArg Site (descended_tree r .here)) (descended_embed r .here) (embed c))

theorem emitted {read : Nat→Option A} {reserve : Nat→ℝ} (v : View A (some w) u)
    (r : Route w t u) (base lo : Nat)
    (valid : Valid read reserve (base+nodes r) lo v) (child : Child A w t) (mem : child∈emit v r []) :
    child.head.id=base+nodes child.route := by
  induction u generalizing lo with
  | vertex b =>
    cases v with
    | quiet => simp [emit] at mem
    | real b j i a =>
      rw [emit] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact valid.1
  | join l v_ r_ il ir =>
    cases v with
    | quiet => simp [emit] at mem
    | clock v pos rad j band left right =>
      rw [emit] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact valid.1
    | share w j band left right =>
      rw [emit,←List.nil_append (emit right (.right r) []),NativeColdFrontier.suffix] at mem
      rcases List.mem_append.mp mem with first|last
      · exact il left (.left r) lo (by simpa only [nodes,Nat.add_assoc] using valid.2.2.1) first
      · exact ir right (.right r) (lo+rank.lpack l)
          (by simpa only [nodes,Nat.add_assoc] using valid.2.2.2) last

theorem direct {read : Nat→Option A} {reserve : Nat→ℝ} {base lo : Nat} {l r : ClockTree}
    (left : View A (some w) l) (right : View A (some w) r)
    (before : Valid read reserve (base+1) lo left)
    (after_ : Valid read reserve (base+1+size l) (lo+rank.lpack l) right)
    (child : Child A w (.join l w r)) (mem : child∈children left right) :
    child.head.id=base+nodes child.route := by
  let top := Route.here (w:=w) (.join l w r)
  change child∈emit left (.left top) (emit right (.right top) []) at mem
  rw [←List.nil_append (emit right (.right top) []),NativeColdFrontier.suffix] at mem
  rcases List.mem_append.mp mem with first|last
  · exact emitted left (.left top) base lo (by simpa [top,nodes] using before) child first
  · exact emitted right (.right top) base (lo+rank.lpack l) (by simpa [top,nodes,Nat.add_assoc] using after_) child last

end UndirectedSSSP.NativePhysicalReserveRoutes
