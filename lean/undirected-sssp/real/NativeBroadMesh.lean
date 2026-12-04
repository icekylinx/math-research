import NativeBroadProgram

/-! Divide each shared component's global unit-octave indices by the
wide exponent. Physical roles receive a genuine role representative of
their component by one integer bucket pass. Empty price classes need
no designated role. -/
noncomputable section
namespace UndirectedSSSP.NativeBroadMesh
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeBroadSites (Class codes ranks)
open NativeBroadRows (Row)
open NativeBroadTables (input block bottom ideal)
open NativeRoundedWide (W exponent)
variable {n m r h : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
variable (site : Fin r → Fin q.addresses.size) (edges : OriginalSSSP.Edges r h) (mac : Fin h → Bool)
set_option quotPrecheck false
local notation "N" => q.addresses.size

def project : Vector (Row N) h := Vector.ofFn (fun i => ⟨site (edges.get i).left,site (edges.get i).right,mac i⟩)
variable (bank : Vector (Row q.addresses.size) h)
local notation "G" => input q bank
local notation "B" => NativeClassSpans.Block (G)

def tags :=
  let short := codes q
  let broad := (NativeClassSpans.parts (G)).2.owner
  Vector.ofFn (fun r => (short.get (site r)).map broad.get)

def representatives :=
  let owner := tags q site bank
  (BusinessIndex.bucketed owner.get (List.finRange r)).map List.head?

def classes :=
  let tag := tags q site bank
  let names := representatives q site bank
  Vector.ofFn (fun v : Fin r => (tag.get v).elim v (fun c => (names.get c).getD v))

def floors :=
  let tag := tags q site bank
  let roots := NativeClassSpans.roots (G)
  let origins := (G).base
  Vector.ofFn (fun v : Fin r => (tag.get v).elim 1 (fun c => origins.get (roots.get c)))

def levels :=
  let src := codes q
  let octaves := ranks q
  let offsets := NativeBroadProgram.offsets q bank
  let p := exponent N
  Vector.ofFn (fun v : Fin r =>
    let x := site v
    (src.get x).elim 0 (fun a => (offsets.get a+octaves.get x)/p))

theorem tag {v : Fin r} {a : Class q} (atRole : (codes q).get (site v)=some a) :
    (tags q site bank).get v=some (block q bank a) := by
  have read : (tags q site bank).get v=((codes q).get (site v)).map (NativeClassSpans.block (G)) := Vector.getElem_ofFn _
  rw [read,atRole]; rfl

theorem representative {v : Fin r} {c : B} (marked : (tags q site bank).get v=some c) :
    ∃u,(representatives q site bank).get c=some u ∧ (tags q site bank).get u=some c := by
  let t := tags q site bank
  let xs := (BusinessIndex.bucketed t.get (List.finRange r)).get c
  have mem (a : Fin r) : a∈xs ↔ t.get a=some c := by
    dsimp only [xs]; rw [BusinessIndex.bucketed_at]
    simp only [List.mem_filter,FiniteMetric.member_range,true_and,decide_eq_true_eq]
  have r : (representatives q site bank).get c=xs.head? := Vector.getElem_map _ c.isLt
  have contains := (mem v).mpr marked
  cases e : xs with
  | nil => rw [e] at contains; contradiction
  | cons a as => exact ⟨a,r.trans (by rw [e]; rfl),(mem a).mp (e ▸ List.mem_cons_self)⟩

theorem same_tag {u v : Fin r} {c : B} (one : (tags q site bank).get u=some c) (two : (tags q site bank).get v=some c) :
    (classes q site bank).get u=(classes q site bank).get v := by
  obtain ⟨a,head,_⟩ := representative q site bank one
  have read (x : Fin r) : (classes q site bank).get x=((tags q site bank).get x).elim x (fun c => ((representatives q site bank).get c).getD x) := Vector.getElem_ofFn _
  rw [read,read,one,two]; simp [head]

private theorem floor_read (v : Fin r) : (floors q site bank).get v=((tags q site bank).get v).elim 1 (NativeClassSpans.bottom (G)) := Vector.getElem_ofFn _

set_option maxHeartbeats 3200000 in
theorem floor_pos (v : Fin r) : 0<(floors q site bank).get v := by
  rw [floor_read]; cases eq : (tags q site bank).get v with
  | none => exact zero_lt_one
  | some a => exact NativeBroadTables.positive q bank ((NativeClassSpans.roots (G)).get a)

private theorem divide {a w : ℝ≥0} {i p : Nat} (positive : 0<p) (f : NativeOctaveOffsets.Fits a w i) :
    a*(2^p)^(i/p)≤w ∧ w<a*(2^p)^(i/p+1) := by
  rw [←pow_mul,←pow_mul]
  have low : p*(i/p)≤i := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self i p
  have rest := Nat.mod_add_div i p
  have small := Nat.mod_lt i positive
  have high : i+1≤p*(i/p+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) low) zero_le).trans f.1,
    f.2.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) high) zero_le)⟩

theorem enclosure (v : Fin r) (positive : 0<W q (site v)) :
    let b := (floors q site bank).get ((classes q site bank).get v)
    let j := (levels q site bank).get v
    b*(2^exponent N)^j≤W q (site v) ∧ W q (site v)<b*(2^exponent N)^(j+1) := by
  obtain ⟨a,pin,_⟩ := NativeBroadSites.packed_at q positive
  have marked := tag q site bank pin
  obtain ⟨u,head,owns⟩ := representative q site bank marked
  have cls : (classes q site bank).get v=u := by
    have r : (classes q site bank).get v=((tags q site bank).get v).elim v (fun c => ((representatives q site bank).get c).getD v) := Vector.getElem_ofFn _
    rw [r,marked]; simp [head]
  have root : (floors q site bank).get u=bottom q bank a := by rw [floor_read,owns]; rfl
  have lev : (levels q site bank).get v=(ideal q bank a+(ranks q).get (site v))/exponent N := by
    have r : (levels q site bank).get v=((codes q).get (site v)).elim 0 (fun c => ((NativeBroadProgram.offsets q bank).get c+(ranks q).get (site v))/exponent N) := Vector.getElem_ofFn _
    rw [r,pin,Option.elim_some,NativeBroadProgram.offset]
  have atRank := NativeOctaveOffsets.translate (NativeBroadTables.fits q bank a) ((ranks q).get (site v))
  rw [←(NativeBroadSites.rooted q positive pin).2] at atRank
  dsimp only
  rw [cls,root,lev]
  exact divide (by unfold exponent; omega) atRank

def mesh : LocalCopies.Mesh r :=
  let prices := NativeRoundedWide.data q
  let owner := classes q site bank
  let low := floors q site bank
  let rank := levels q site bank
  { radius := fun v => (prices.get (site v)).1
    factor := (2:ℝ)^exponent N
    component := owner.get
    bottom := fun v => low.get v
    level := rank.get
    nonnegative := fun v => (prices.get (site v)).1.property
    one := one_le_pow₀ (by norm_num)
    basePositive := fun v => by exact_mod_cast floor_pos q site bank v
    lower := fun x positive => by exact_mod_cast (enclosure q site bank x (by exact_mod_cast positive : 0<W q (site x))).1
    upper := fun x positive => by exact_mod_cast (enclosure q site bank x (by exact_mod_cast positive : 0<W q (site x))).2 }

theorem names : LocalPlacement.NamesNear edges (mesh q site (project q site edges mac)) mac := by
  intro x y i inc clear px py left right
  let bank := project q site edges mac
  have posX : 0<W q (site x) := by exact_mod_cast px
  have posY : 0<W q (site y) := by exact_mod_cast py
  change (W q (site x):ℝ)≤((2:ℝ)^exponent N)^2*(W q (site y):ℝ) at left
  change (W q (site y):ℝ)≤((2:ℝ)^exponent N)^2*(W q (site x):ℝ) at right
  have lp : W q (site x)≤((2:ℝ≥0)^exponent N)^2*W q (site y) := by exact_mod_cast left
  have rp : W q (site y)≤((2:ℝ≥0)^exponent N)^2*W q (site x) := by exact_mod_cast right
  have oriented {u v : Fin r} (src : (edges.get i).left=u) (dst : (edges.get i).right=v)
      (near : NativeGrid.joined (W q) (2^exponent N) (site u) (site v)) :
      (classes q site bank).get u=(classes q site bank).get v := by
    have row : bank.get i=⟨site u,site v,mac i⟩ := (Vector.getElem_ofFn i.isLt).trans (by rw [src,dst])
    obtain ⟨a,b,ha,hb,common⟩ := NativeBroadRows.actual q bank (i:=i) (row ▸ clear) (row ▸ near)
    rw [row] at ha hb
    exact same_tag q site bank (tag q site bank ha) ((tag q site bank hb).trans (congrArg some common.symm))
  obtain ⟨e,atE,_,orientation⟩ := inc
  obtain rfl := Option.some.inj atE
  rcases orientation with ⟨a,b⟩|⟨a,b⟩
  · exact oriented a b ⟨posX,posY,lp,rp⟩
  · exact (oriented a b ⟨posY,posX,rp,lp⟩).symm

end UndirectedSSSP.NativeBroadMesh
