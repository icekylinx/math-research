import NativeGateNames
import NativeGateShells

/-! The actual condensation sweeps retain geometric witnesses on both sides
of the same state. Their shell ranks bound its true extended radius by a
fixed polynomial factor times the attained directional seed. -/
noncomputable section
namespace UndirectedSSSP.NativeGateCoordinates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRadialCompiler (parameters radial distortion budgets)
open NativeWideRows (edges mesh macroRow)
open NativeWideDefining (Vertex role)
open NativeShadowGeometry (Price Block blocks)
open NativeWideBlocks (decode index)
open NativeShadowSeeds (block)
open NativeGateNames (input)
open ReferenceShadows (Stamp)
open ReferenceGateWindows (Code)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
local notation "net" => NativeWideBlocks.net E M mac (fun _ => true)

def rank (x : Vertex q) : Lex (Nat×ℝ) := NativeWideOrder.rank M (decode x)
def representative (c : Block q) : Vertex q := (NativeRadialSCC.components net).2.roots.get c.rev
def classRank (c : Block q) := rank q (representative q c)

theorem representative_block (c : Block q) : block q (representative q c)=c := by
  change ((NativeRadialSCC.components net).2.owner.get
    (index (decode ((NativeRadialSCC.components net).2.roots.get c.rev)))).rev=c
  rw [NativeWideBlocks.index_decode]
  have same := (NativeRadialSCC.valid net).root c.rev
  exact (congrArg Fin.rev same).trans (Fin.rev_rev c)

private theorem near_names : LocalPlacement.NamesNear E M mac := NativeWideRows.mesh_names q 4
private theorem factor_one : 1<(M).factor := by
  change 1<(2:ℝ)^NativeWideRows.exponent N
  exact one_lt_pow₀ (by norm_num) (by unfold NativeWideRows.exponent; omega)

theorem rank_class (x : Vertex q) : rank q x=classRank q (block q x) := by
  have same : NativeWideBlocks.position E M mac (fun _ => true) (decode x)=
      NativeWideBlocks.position E M mac (fun _ => true) (decode (representative q (block q x))) :=
    (representative_block q (block q x)).symm
  obtain ⟨forward,backward⟩ := (NativeWideBlocks.exact_classes E M mac (fun _ => true) _ _).mp same
  exact le_antisymm (NativeWideOrder.path_le M (admit:=fun _ => true) (near_names q) (factor_one q) forward)
    (NativeWideOrder.path_le M (admit:=fun _ => true) (near_names q) (factor_one q) backward)

theorem row_order (limit : Nat) (rev : Bool) {c d : Block q}
    (step : d∈ShadowCompiler.rows (input q limit) rev c) :
    if rev then classRank q d.rev≤classRank q c.rev else classRank q c≤classRank q d := by
  obtain ⟨edge,kept,destination⟩ := List.mem_map.mp step
  obtain ⟨present,test⟩ := List.mem_filter.mp kept
  obtain ⟨a,physical,rfl⟩ := List.mem_map.mp present
  obtain ⟨normal,test⟩ := Bool.and_eq_true_iff.mp test
  have cheap : NativeWideBlocks.reset mac a=false := Bool.not_eq_true' _ |>.mp normal
  obtain strict | ⟨equal,_⟩ := NativeWideOrder.row_order M (near_names q) (factor_one q) physical cheap
  all_goals
    have order : rank q (index a.tail)≤rank q (index a.head) := by
      simp only [rank,NativeWideBlocks.decode_index]
      first | exact strict.le | exact equal.le
    rw [rank_class,rank_class] at order
    have source := (of_decide_eq_true test).1
    cases rev
    · change block q (index a.tail)=c at source
      change block q (index a.head)=d at destination
      simpa only [source,destination,Bool.false_eq_true,ite_false] using order
    · change (block q (index a.head)).rev=c at source
      change (block q (index a.tail)).rev=d at destination
      have src := congrArg Fin.rev source
      have dst := congrArg Fin.rev destination
      simp only [Fin.rev_rev] at src dst
      simpa only [src,dst,ite_true] using order

theorem reachable_order (limit : Nat) (rev : Bool) {c d : Block q}
    (path : GateSweep.reaches (ShadowCompiler.rows (input q limit) rev) c d) :
    if rev then classRank q d.rev≤classRank q c.rev else classRank q c≤classRank q d := by
  cases rev
  · induction path with
    | nil => exact le_rfl
    | cons first _ ih => exact (row_order q limit false first).trans ih
  · induction path with
    | nil => exact le_rfl
    | cons first _ ih => exact ih.trans (row_order q limit true first)

def coordinate (x : Vertex q) : ℝ≥0 := NativeRoundedWide.W q (role q x).site
def seedFactor : ℝ≥0 :=
  let D := distortion N
  let F := (2+(radial N).eta)*NativeRadialAttenuation.pathFactor (parameters N).half (radial N)+1
  2*D*F*(D*(ReferencePivots.cap N:ℝ≥0)+2)

theorem coordinate_bound (x : Vertex q) :
    coordinate q x≤seedFactor q*NativeGatePrices.star q (role q x).site := by
  have bound := NativeStemPrices.bounds q (role q x).site
  exact (NativeRoundedWide.bracket q (role q x).site).1.trans (bound.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_left bound.2.2.2.2.1 zero_le).trans_eq (mul_assoc ..).symm))

theorem star_coordinate (x : Vertex q) : NativeGatePrices.star q (role q x).site≤3*coordinate q x := by
  exact (NativeRoundedWide.star q (role q x).site).trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

theorem mesh_coordinate (x : Vertex q) : (M).radius (decode x).site=(coordinate q x:ℝ) := by
  change (NativeRoundedWide.W q (NativeWideRows.physicalSite (decode x).site):ℝ)=_
  congr 2
  apply Fin.ext
  have fits : (decode x).site.val/8<N := by have bound := (decode x).site.isLt; omega
  simp [NativeWideRows.physicalSite,role,NativeRoles.Address.decode,fits]

theorem seed_member (limit : Nat) (c : Block q) {tag : Stamp}
    (found : (NativeGateNames.front q limit).get c=(tag:Code)) :
    ∃ x,block q x=c ∧ coordinate q x≤seedFactor q*(ofLex tag).1 := by
  rw [NativeGateNames.front_at] at found
  have price := (NativeGateNames.stamp_finite.mp found).1
  have large : limit≤((NativeShadowSeeds.groups q).get c).length := by
    by_contra no
    rw [NativeShadowSeeds.seed_at,ite_eq_right no] at price
    simp at price
  have nonempty : (NativeShadowSeeds.groups q).get c≠[] := by
    intro empty
    rw [NativeShadowSeeds.seed_at,ite_eq_left large,empty,NativeShadowSeeds.minimum] at price
    simp at price
  obtain ⟨x,member,attains⟩ := NativeShadowSeeds.attained (price:=fun x : Vertex q =>
    (NativeGatePrices.star q (role q x).site:Price)) nonempty
  rw [NativeShadowSeeds.seed_at,ite_eq_left large,attains] at price
  have exact := WithTop.coe_inj.mp price
  exact ⟨x,(NativeShadowSeeds.grouped q x c).mp member,exact ▸ coordinate_bound q x⟩

theorem reached_state (limit : Nat) (rev : Bool) (x : Vertex q) {tag : Stamp}
    (reached : ReferenceGateWindows.Reached (input q limit) rev
      (if rev then (block q x).rev else block q x) tag) :
    ∃ a,(if rev then rank q x≤rank q a else rank q a≤rank q x) ∧
      coordinate q a≤seedFactor q*(ofLex tag).1 := by
  obtain ⟨c,path,initial | ⟨edge,present,enabled,dest,value⟩⟩ := reached
  · have order := reachable_order q limit rev path
    cases rev
    · obtain ⟨a,atA,pay⟩ := seed_member q limit c initial
      refine ⟨a,?_,pay⟩
      change classRank q c≤classRank q (block q x) at order
      simpa only [rank_class,atA,Bool.false_eq_true,ite_false] using order
    · change (NativeGateNames.back q limit).get c=(tag:Code) at initial
      rw [NativeGateNames.back_at] at initial
      obtain ⟨a,atA,pay⟩ := seed_member q limit c.rev initial
      refine ⟨a,?_,pay⟩
      change classRank q ((block q x).rev).rev≤classRank q c.rev at order
      simpa only [rank_class,atA,Fin.rev_rev,ite_true] using order
  · obtain ⟨a,physical,rfl⟩ := List.mem_map.mp present
    have order := reachable_order q limit rev path
    have pays := NativeShadowGeometry.endpoint_radius q a physical (.inr enabled)
    change NativeGateNames.stamp (NativeWideBlocks.price E a) _=(tag:Code) at value
    have price := WithTop.coe_inj.mp (NativeGateNames.stamp_finite.mp value).1
    cases rev
    · change block q (index a.head)=c at dest
      refine ⟨index a.head,?_,?_⟩
      · change classRank q c≤classRank q (block q x) at order
        simpa only [rank_class,dest,Bool.false_eq_true,ite_false] using order
      · exact (coordinate_bound q _).trans (mul_le_mul_of_nonneg_left
          (((le_max_right _ _).trans pays).trans_eq price) zero_le)
    · change (block q (index a.tail)).rev=c at dest
      refine ⟨index a.tail,?_,?_⟩
      · have source := congrArg Fin.rev dest
        simp only [Fin.rev_rev] at source
        change classRank q ((block q x).rev).rev≤classRank q c.rev at order
        simpa only [rank_class,source,Fin.rev_rev,ite_true] using order
      · exact (coordinate_bound q _).trans (mul_le_mul_of_nonneg_left
          (((le_max_left _ _).trans pays).trans_eq price) zero_le)

def radiusFactor : ℝ≥0 := 3*((2:ℝ≥0)^NativeWideRows.exponent N)^3*seedFactor q
def gateFactor : ℝ≥0 := max 1 (radiusFactor q)

/-- The two finite, attained sweeps control the extended radius at their
common state, with no path-length or unknown absolute exponent factor. -/
theorem radius_bound (limit : Nat) (x : Vertex q) {incoming outgoing : Stamp}
    (left : ShadowCompiler.income (input q limit) x=(incoming:Code))
    (right : ShadowCompiler.outgo (input q limit) x=(outgoing:Code)) :
    NativeGatePrices.star q (role q x).site≤radiusFactor q*max (ofLex incoming).1 (ofLex outgoing).1 := by
  obtain ⟨a,before,payA⟩ := reached_state q limit false x (ReferenceGateWindows.values_origin _ false left)
  obtain ⟨b,after,payB⟩ := reached_state q limit true x (ReferenceGateWindows.values_origin _ true right)
  have shell := NativeGateShells.sandwiched M before after
  change (M).radius (decode x).site≤(M).factor^3*max ((M).radius (decode a).site) ((M).radius (decode b).site) at shell
  rw [mesh_coordinate,mesh_coordinate,mesh_coordinate] at shell
  have shellNN : coordinate q x≤((2:ℝ≥0)^NativeWideRows.exponent N)^3*max (coordinate q a) (coordinate q b) := by
    change (coordinate q x:ℝ)≤((2:ℝ)^NativeWideRows.exponent N)^3*
      max (coordinate q a:ℝ) (coordinate q b:ℝ) at shell
    exact_mod_cast shell
  have both : max (coordinate q a) (coordinate q b)≤seedFactor q*max (ofLex incoming).1 (ofLex outgoing).1 :=
    max_le (payA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le))
      (payB.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le))
  calc
    _ ≤ 3*coordinate q x := star_coordinate q x
    _ ≤ 3*(((2:ℝ≥0)^NativeWideRows.exponent N)^3*(seedFactor q*max (ofLex incoming).1 (ofLex outgoing).1)) := by
      gcongr
      exact shellNN.trans (mul_le_mul_of_nonneg_left both zero_le)
    _ = _ := by unfold radiusFactor; ring

private theorem erase_mono : Monotone ReferenceGateWindows.erase := by
  intro a b order
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe
  · exact le_rfl
  · simp at order
  · exact le_top
  · rcases Prod.Lex.toLex_le_toLex.mp (WithTop.coe_le_coe.mp order) with lt | ⟨same,_⟩
    · exact WithTop.coe_le_coe.mpr lt.le
    · exact WithTop.coe_le_coe.mpr same.le

private theorem finite_of_le {a : Code} {tag : Stamp} (order : a≤(tag:Code)) : ∃ b : Stamp,a=(b:Code) := by
  induction a using WithTop.recTopCoe
  · simp at order
  · exact ⟨_,rfl⟩

theorem packet_bound (limit : Nat) (x : Vertex q) {p : NativeGateRangeAssembly.Packet}
    (found : (NativeGateRangeAssembly.Packets (input q limit)).get x=some p) :
    (ofLex p.directional).1≤(ofLex p.gate).1 ∧ (ofLex p.gate).1≤gateFactor q*(ofLex p.directional).1 := by
  obtain ⟨direction,gate⟩ := (NativeGateRangeAssembly.packet_exact _ _).mp found
  have lo : ShadowCompiler.income (input q limit) x≤(p.directional:Code) := by
    rw [←direction]
    exact le_max_left _ _
  have hi : ShadowCompiler.outgo (input q limit) x≤(p.directional:Code) := by
    rw [←direction]
    exact le_max_right _ _
  obtain ⟨incoming,left⟩ := finite_of_le lo
  obtain ⟨outgoing,right⟩ := finite_of_le hi
  have realDirection : max (ofLex incoming).1 (ofLex outgoing).1=(ofLex p.directional).1 := by
    change max (ShadowCompiler.income (input q limit) x) (ShadowCompiler.outgo (input q limit) x)=(p.directional:Code) at direction
    rw [left,right] at direction
    have mapped := congrArg ReferenceGateWindows.erase direction
    rw [erase_mono.map_max] at mapped
    exact WithTop.coe_inj.mp mapped
  have radius := radius_bound q limit x left right
  rw [realDirection] at radius
  have realGate : (ofLex p.gate).1=max (ofLex p.directional).1 (NativeGatePrices.star q (role q x).site) := by
    change max (NativeGateRangeAssembly.directional (input q limit) x) ((input q limit).radius x)=(p.gate:Code) at gate
    rw [direction] at gate
    have mapped := congrArg ReferenceGateWindows.erase gate
    rw [erase_mono.map_max] at mapped
    exact (WithTop.coe_inj.mp mapped).symm
  refine ⟨NativeGateRangeAssembly.packet_spacing _ _ found,?_⟩
  rw [realGate]
  exact max_le (le_mul_of_one_le_left zero_le (le_max_left _ _))
    (radius.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le))

end UndirectedSSSP.NativeGateCoordinates
