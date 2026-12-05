import NativePhysicalViewBudget

/-! The real postorder reserve table funds every packet of its compiled
view. All distance equalities are restricted to genuinely named sites;
unoccupied fallback addresses never enter the bound. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativePhysicalIncomeFunding
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children)
open NativeColdRegistration (Valid)
open NativeClockGaps (Anchors Leg)
open NativeCappedMetricPlaces (Place)
open NativeReserveMetricBounds (names span)
open NativePhysicalReserveTree (bill)
open NativePhysicalReserveTable (subtree embed number)
open NativePhysicalReserveAnchors (offset)
open NativePhysicalPacketStreams (words headWords)
open NativePhysicalViewBudget (Funded)
open MarkTree (Site)
open OrderedCuts (rank)
variable {A V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : Anchors A V}

theorem subtree_names {t : Tree} (name : Site t→Option A) (c : AffordablePlacement.Container t) :
    (names (subtree c) (name ∘ embed c)).Sublist (names t name) := by
  induction c with
  | here => exact .refl _
  | @left l w r c ih =>
    have combined : names (l.join w r) name=names l (name ∘ Site.left)++names r (name ∘ Site.right) := by
      simp only [names,NativeColdLeaves.listed,List.filterMap_append]
    rw [combined]
    exact (ih (name ∘ Site.left)).trans (List.sublist_append_left _ _)
  | @right l w r c ih =>
    have combined : names (l.join w r) name=names l (name ∘ Site.left)++names r (name ∘ Site.right) := by
      simp only [names,NativeColdLeaves.listed,List.filterMap_append]
    rw [combined]
    exact (ih (name ∘ Site.right)).trans (List.sublist_append_right _ _)

variable (dist : A→A→ℝ≥0) (triangle : ∀a b c,dist a c≤dist a b+dist b c)
variable {full : Tree} (real : Site full→Option A) (roads : ∀a b,Leg G pts a b)
variable (read : Nat→Option A) (numbered : ∀x,read (rank x)=real x)
local notation "reserve" => NativePhysicalReserveTable.reserve roads full real
local notation "spare" => NativePhysicalReserveTable.spare roads full real

include numbered in
theorem named {t : Tree} {name : Site t→Option A} {id lo : Nat} (place : Place real t name id lo)
    {p : Option ℝ} (view : View A p t) (valid : Valid read reserve id lo view) :
    names t name=words view := by
  cases place with
  | physical c =>
    have named : real ∘ embed c=fun x => read (offset c+rank x) := by
      funext x
      rw [←NativePhysicalReserveAnchors.position c x]
      exact (numbered (embed c x)).symm
    rw [named]
    exact NativePhysicalPacketStreams.actual read reserve view (number c) (offset c) valid

include numbered in
theorem named_sublist {t : Tree} {name : Site t→Option A} {id lo : Nat} (place : Place real t name id lo)
    {p : Option ℝ} (view : View A p t) (valid : Valid read reserve id lo view) :
    (words view).Sublist (names full real) := by
  rw [←named real roads read numbered place view valid]
  cases place with
  | physical c => exact subtree_names real c

variable (priced : ∀a∈names full real,∀b∈names full real,bill (roads a b)=dist a b)

include triangle numbered priced in
theorem radius {t : Tree} {name : Site t→Option A} {id lo : Nat} (place : Place real t name id lo)
    {p : Option ℝ} (head : Head A t) (valid : Valid read reserve id lo (head.view (p:=p))) :
    spare head.id≤span dist (headWords head) := by
  have index := NativeCappedPhysicalOrigins.id_eq head valid
  rw [index]
  rw [←NativePhysicalPacketStreams.head_words head p,←named real roads read numbered place (head.view (p:=p)) valid]
  cases place with
  | physical c =>
    exact NativeReserveMetricBounds.table dist triangle roads full real c
      (fun a ha b hb => priced a ((subtree_names real c).subset ha) b ((subtree_names real c).subset hb))

include triangle numbered priced in
theorem funded (fallback : A) {t : Tree} {name : Site t→Option A} {id lo : Nat}
    (place : Place real t name id lo) {p : Option ℝ} (view : View A p t)
    (valid : Valid read reserve id lo view) : Funded dist read fallback spare roads view := by
  induction t generalizing p id lo with
  | vertex b => cases view <;> trivial
  | join l w r il ir =>
    have leftPlace : Place real l (name ∘ Site.left) (id+1) lo := by
      simpa only [NativePhysicalReserveRoutes.nodes,NativeCappedPhysicalOrigins.offset,Nat.zero_add,Nat.add_zero,
        NativeCappedShape.embed,Function.comp_def] using
        NativeCappedMetricPlaces.child real place (NativeColdTerminal.Route.left (.here (.join l w r)))
    have rightPlace : Place real r (name ∘ Site.right) (id+1+NativeClockBlueprint.size l) (lo+rank.lpack l) := by
      simpa only [NativePhysicalReserveRoutes.nodes,NativeCappedPhysicalOrigins.offset,Nat.zero_add,Nat.add_zero,
        NativeCappedShape.embed,Function.comp_def,Nat.add_assoc] using
        NativeCappedMetricPlaces.child real place (NativeColdTerminal.Route.right (.here (.join l w r)))
    cases view with
    | quiet => trivial
    | share w j band left right =>
      exact ⟨il leftPlace left valid.2.2.1,ir rightPlace right valid.2.2.2⟩
    | clock w pos rad j band left right =>
      refine ⟨il leftPlace left valid.2.2.2.2.1,ir rightPlace right valid.2.2.2.2.2,?_⟩
      have info (sub : Child A w (.join l w r)) (member : sub∈children left right) :
          Place real sub.tree (name ∘ NativeCappedShape.embed sub.route)
            (id+NativePhysicalReserveRoutes.nodes sub.route) (lo+NativeCappedPhysicalOrigins.offset sub.route) ∧
          Valid read reserve (id+NativePhysicalReserveRoutes.nodes sub.route)
            (lo+NativeCappedPhysicalOrigins.offset sub.route) (sub.head.view (p:=some w)) := by
        obtain ⟨u,good,_⟩ := NativeCappedPhysicalOrigins.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2 sub member
        have id_ := NativePhysicalReserveRoutes.direct left right valid.2.2.2.2.1 valid.2.2.2.2.2 sub member
        have exact_ := (NativeCappedPhysicalOrigins.id_eq sub.head good).symm.trans id_
        exact ⟨NativeCappedMetricPlaces.child real place sub.route,exact_ ▸ good⟩
      cases selected : children left right with
      | nil => trivial
      | cons hd tail =>
        have source (sub : Child A w (.join l w r)) (member : sub∈hd::tail) : sub∈children left right := selected ▸ member
        have first (sub : Child A w (.join l w r)) (member : sub∈hd::tail) :
            (headWords sub.head).head?=some (NativePhysicalPackets.anchor read fallback sub.head) :=
          NativePhysicalPacketStreams.anchor roads read reserve sub.head (info sub (source sub member)).2 fallback
        have owned (sub : Child A w (.join l w r)) (member : sub∈hd::tail) :
            NativePhysicalPackets.anchor read fallback sub.head∈names full real := by
          have bound := named_sublist real roads read numbered (info sub (source sub member)).1
            (sub.head.view (p:=some w)) (info sub (source sub member)).2
          rw [NativePhysicalPacketStreams.head_words] at bound
          exact bound.subset (List.mem_of_head? (first sub member))
        have parent : rad≤2*(span dist (words left++words right):ℝ) := by
          have radBound := radius dist triangle real roads read numbered priced place
            (.clock w pos rad j band left right) valid
          rw [show rad=reserve id from valid.2.1,NativePhysicalReserveTable.reserve]
          have ident : j=id := valid.1
          change spare j≤span dist (words left++words right) at radBound
          rw [ident] at radBound
          exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr radBound) (by norm_num)
        have joined := NativePhysicalPacketStreams.children_words left right
        rw [selected] at joined
        have result := NativePhysicalPacketIncome.local_income dist triangle read fallback spare roads hd tail
          (fun x => headWords x.head) rad (by rw [joined];exact parent)
          (fun sub mem => radius dist triangle real roads read numbered priced (info sub (source sub mem)).1
            sub.head (info sub (source sub mem)).2) first
          (fun a ha b hb => priced _ (owned a ha) _ (owned b hb))
        simpa only [selected,joined] using result

end UndirectedSSSP.NativePhysicalIncomeFunding
