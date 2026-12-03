import NativeRadialAttenuation
import NativeProtectedWords
import MultiGrid

/-! Section 7's large-interior-peak exclusion. A putative peak selects the
nearest below-threshold endpoints. Their adjacent strict up/down steps
exclude the weak directions that would allow larger terminal radii. -/
namespace UndirectedSSSP.RadialWidePeak

open scoped NNReal
open Bottleneck (Path)
open NativeRadialEnvelope (Link Directed Parameters SupportWalk links distance eligible_iff)
open OriginalOutput (Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

theorem trim {z : Nat → ℝ} {E : ℝ} {a b c : Nat} (ab : a≤b) (bc : b≤c)
    (start : z a≤E) (peak : E<z b) (finish : z c≤E) :
    ∃ x y, a≤x ∧ x<b ∧ b<y ∧ y≤c ∧ z x≤E ∧ E<z (x+1) ∧ E<z (y-1) ∧ z y≤E := by
  classical
  have previous : ∃ d,d≤b-a ∧ z (b-d)≤E := ⟨b-a,le_rfl,by simpa [Nat.sub_sub_self ab] using start⟩
  have later : ∃ d,d≤c-b ∧ z (b+d)≤E := ⟨c-b,le_rfl,by simpa [Nat.add_sub_of_le bc] using finish⟩
  let left := Nat.find previous
  let right := Nat.find later
  obtain ⟨leftLe,belowLeft⟩ := Nat.find_spec previous
  obtain ⟨rightLe,belowRight⟩ := Nat.find_spec later
  change left≤b-a at leftLe
  change z (b-left)≤E at belowLeft
  change right≤c-b at rightLe
  change z (b+right)≤E at belowRight
  have leftPos : 0<left := by
    by_contra! zero
    have eq : left=0 := by omega
    simp [eq] at belowLeft
    exact (not_lt_of_ge belowLeft) peak
  have rightPos : 0<right := by
    by_contra! zero
    have eq : right=0 := by omega
    simp [eq] at belowRight
    exact (not_lt_of_ge belowRight) peak
  refine ⟨b-left,b+right,by omega,by omega,by omega,by omega,belowLeft,?_,?_,belowRight⟩
  · by_contra! bad
    have shorter : z (b-(left-1))≤E := by simpa only [show b-(left-1)=b-left+1 by omega] using bad
    have lb := Nat.find_min' previous (m:=left-1) ⟨by omega,shorter⟩
    change left≤left-1 at lb
    omega
  · by_contra! bad
    have shorter : z (b+(right-1))≤E := by simpa only [show b+(right-1)=b+right-1 by omega] using bad
    have lb := Nat.find_min' later (m:=right-1) ⟨by omega,shorter⟩
    change right≤right-1 at lb
    omega

/-- The small endpoint radii control the fraction of a retained protected
word's length that can be charged to its own radial detours. -/
theorem length_bound {V S rs re E eta chi C delta : ℝ}
    (vpos : 0≤V) (etaPos : 0≤eta) (cpos : 0≤C)
    (smallChi : chi≤1/24) (smallEta : eta*C≤3/64)
    (left : rs≤chi*V) (right : re≤chi*V)
    (support : S≤C*(V+rs+re))
    (host : delta≤2*E+eta*S) (potential : V≤3*delta+5*re+rs) : V≤12*E := by
  have r : V+rs+re≤(1+2*chi)*V := by linarith
  have s : eta*S≤(eta*C)*((1+2*chi)*V) := by
    have pay := support.trans (mul_le_mul_of_nonneg_left r cpos)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left pay etaPos
  have shape : (1+2*chi)*V≤(13/12)*V := by
    apply mul_le_mul_of_nonneg_right _ vpos
    linarith
  have rate : eta*S≤(13/256)*V := calc
    _ ≤ (eta*C)*((1+2*chi)*V) := s
    _ ≤ (eta*C)*((13/12)*V) := mul_le_mul_of_nonneg_left shape (mul_nonneg etaPos cpos)
    _ ≤ (3/64)*((13/12)*V) := by gcongr
    _ = _ := by ring
  have paid := mul_le_mul_of_nonneg_right smallChi vpos
  linarith

/-- One scalar shell factor for every subword, including the two end sites. -/
def factor (C eta chi F : ℝ) : ℝ := 1+12*((1+eta)*C*(1+2*chi)+F*(1+chi))

theorem factor_one {C eta chi F : ℝ} (cpos : 0≤C) (etaPos : 0≤eta) (chiPos : 0≤chi) (fpos : 0≤F) :
    1≤factor C eta chi F := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem factor_bound {t eta chi F : ℝ} (tpos : 1≤t) (etaPos : 0≤eta) (chiPos : 0≤chi)
    (smallEta : eta*(12*t)≤3/64) (smallChi : chi≤1/24) (fwide : t≤F) :
    factor (12*t) eta chi F≤200*F := by
  have a := mul_le_mul_of_nonneg_left (show (12:ℝ)≤12*t by linarith) etaPos
  have etaFine : eta≤1/256 := by linarith [a.trans smallEta]
  have physical : (1+eta)*(12*t)*(1+2*chi)≤14*t := calc
    _ ≤ (1+(1/256:ℝ))*(12*t)*(1+2*(1/24:ℝ)) := by gcongr
    _ ≤ _ := by linarith
  have fpos : 0≤F := by linarith
  have radial : F*(1+chi)≤F*(1+1/24) := by gcongr
  unfold factor
  linarith

theorem interior_bound {V S rs re S₀ R₀ J₀ J₁ Z E eta chi C F : ℝ}
    (etaPos : 0≤eta) (chiPos : 0≤chi) (cpos : 0≤C) (fpos : 0≤F)
    (left : rs≤chi*V) (right : re≤chi*V) (total : V≤12*E)
    (support : S≤C*(V+rs+re)) (pre : S₀≤S)
    (start : J₀≤E) (increase : J₁≤J₀+(1+eta)*S₀)
    (radius : R₀≤rs+V) (value : Z≤J₁+F*R₀) : Z≤factor C eta chi F*E := by
  have r : V+rs+re≤(1+2*chi)*V := by linarith
  have ss : S₀≤C*(1+2*chi)*V :=
    pre.trans (support.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left r cpos))
  have inc : J₁≤E+((1+eta)*C*(1+2*chi))*V := calc
    _ ≤ J₀+(1+eta)*S₀ := increase
    _ ≤ E+(1+eta)*(C*(1+2*chi)*V) := by gcongr
    _ = _ := by ring
  have rr : R₀≤(1+chi)*V := by linarith
  let gain := (1+eta)*C*(1+2*chi)+F*(1+chi)
  have positive : 0≤gain := by dsimp [gain]; positivity
  calc
    Z ≤ J₁+F*R₀ := value
    _ ≤ (E+((1+eta)*C*(1+2*chi))*V)+F*((1+chi)*V) := add_le_add inc (mul_le_mul_of_nonneg_left rr fpos)
    _ = E+gain*V := by unfold gain; ring
    _ ≤ E+gain*(12*E) := by gcongr
    _ = factor C eta chi F*E := by unfold gain factor; ring

/-- Transfer the abstract triple inequality to the native upper envelope
using its pointwise multiplicative approximation. -/
theorem transfer {z actual : Nat → ℝ} {K D : ℝ} {last : Nat} (dpos : 0≤D)
    (kpos : 0≤K) (lower : ∀ x≤last,z x≤actual x) (upper : ∀ x≤last,actual x≤D*z x)
    (peak : MultiGrid.NoPeak z K last) : MultiGrid.NoPeak actual (D*K) last := by
  intro i j l ij jl hl
  have h := (upper j (jl.trans hl)).trans (mul_le_mul_of_nonneg_left (peak i j l ij jl hl) dpos)
  have e := max_le_max (lower i (ij.trans (jl.trans hl))) (lower l hl)
  simpa only [mul_assoc] using h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e kpos) dpos)

noncomputable section

def net (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m) : List (Link n m) :=
  links (HardeningPipeline.edges es) (NativeRoles.table g) params detours

def Z (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0) :
    Vector ℝ≥0 n :=
  let cache := NativeRoles.table g
  NativeRadialEnvelope.envelope (HardeningPipeline.edges es) cache params detours J (NativeShellBudgets.baseTable cache)

theorem decreases (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J : Fin n → ℝ≥0) {x y : Fin n} (arc : Directed (net g params detours) x y) :
    (Z g params detours J).get y≤(Z g params detours J).get x := by
  let edges := HardeningPipeline.edges es
  let cache := NativeRoles.table g
  let f := NativeShellBudgets.baseTable cache
  obtain ⟨route,value,_⟩ := NativeRadialEnvelope.envelope_exact edges cache params detours J f y
  have dom := (NativeRadialEnvelope.envelope_exact edges cache params detours J f x).2.2 _ (.cons arc route)
  change (NativeRadialEnvelope.envelope edges cache params detours J f).get y ≤
    (NativeRadialEnvelope.envelope edges cache params detours J f).get x
  rwa [value]

private theorem physical_link (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    {x y : Fin n} {id : Fin m} {w : ℝ≥0}
    (inc : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (accept : NativeRadialEnvelope.eligible (NativeRoles.table g) params x y w (detours.get id)=true) :
    Directed (net g params detours) x y := by
  let edges := HardeningPipeline.edges es
  let cache := NativeRoles.table g
  change NativeRadialEnvelope.eligible cache params x y w (detours.get id)=true at accept
  obtain ⟨e,found,weight,ends⟩ := inc
  have read : edges.get id=e := Option.some.inj found
  rw [←read] at weight ends
  have emit (flip : Bool)
      (l : (if flip then (edges.get id).right else (edges.get id).left)=x)
      (r : (if flip then (edges.get id).left else (edges.get id).right)=y) :
      Directed (net g params detours) x y := by
    let out : Link n m := ⟨x,y,distance cache x y w,.physical (id,flip)⟩
    have dart : (id,flip)∈OriginalRows.darts m :=
      List.mem_flatMap.mpr ⟨id,List.mem_finRange _,by cases flip <;> simp⟩
    have chosen : NativeRadialEnvelope.physical edges cache params detours (id,flip)=some out := by
      simp only [NativeRadialEnvelope.physical,l,r,weight,accept,ite_true,out]
    exact ⟨out,List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,dart,chosen⟩),rfl,rfl⟩
  rcases ends with ⟨l,r⟩ | ⟨l,r⟩
  · exact emit false l r
  · exact emit true r l

def radialRadius (g : HardeningPipeline.Geometry es p) (v : Fin n) : ℝ≥0 :=
  ((NativeRoles.table g).get v).radius

theorem radialRadius_eq (g : HardeningPipeline.Geometry es p) (v : Fin n) :
    radialRadius g v=NativeShortestDependencies.radius g v := by rw [radialRadius,NativeRoles.table_read]

/-- A strict increase in the envelope along a radial original edge forces
its starting radius below the applicable strong or disparate margin. -/
theorem endpoint_small (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J : Fin n → ℝ≥0) (chi : ℝ)
    (cpos : 0≤chi) (spos : 0<params.strong) (cmp : 1<params.comparable)
    (sChi : 1/(params.strong:ℝ)≤chi) (gChi : 1/((params.comparable:ℝ)-1)≤chi)
    {id : Fin m} {x y : Fin n} {w : ℝ≥0}
    (inc : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (cutoff : detours.get id≤params.eta*distance (NativeRoles.table g) x y w)
    (up : (Z g params detours J).get x<(Z g params detours J).get y) :
    (radialRadius g x:ℝ)≤chi*w := by
  let cache := NativeRoles.table g
  let a := radialRadius g x
  let b := radialRadius g y
  have asame : (cache.get x).radius=a := rfl
  have bsame : (cache.get y).radius=b := rfl
  have wpos : (0:ℝ)≤w := w.coe_nonneg
  have sa : (0:ℝ)<params.strong := by exact_mod_cast spos
  have cb : (1:ℝ)<params.comparable := by exact_mod_cast cmp
  by_cases zero : a=0
  · rw [show radialRadius g x=0 from zero,NNReal.coe_zero]; positivity
  have apos : 0<a := pos_iff_ne_zero.mpr zero
  have soft : (cache.get x).hard=false := by
    cases h : (cache.get x).hard with
    | false => rfl
    | true => exact (zero (NativeDelays.hard_radius_zero g x h)).elim
  by_cases strong : params.strong*(a+b)≤w
  · have bound : params.strong*a≤w :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0≤b from zero_le)) zero_le).trans strong
    have real : (params.strong:ℝ)*a≤w := by exact_mod_cast bound
    have div : (a:ℝ)≤w/(params.strong:ℝ) := (le_div_iff₀ sa).mpr (by rw [mul_comm]; exact real)
    calc
      _ ≤ _ := div
      _ = (1/(params.strong:ℝ)) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right sChi wpos
  · have weak : w<params.strong*((cache.get x).radius+(cache.get y).radius) := by
      rw [asame,bsame]; exact lt_of_not_ge strong
    have absent : ¬((cache.get y).hard=true ∨
        NativeRadialEnvelope.comparable params.comparable a b=true ∨ b<a) := by
      intro dir
      have ready := (eligible_iff cache params x y w _).mpr
        ⟨soft,cutoff,weak,by simpa only [asame,bsame] using dir⟩
      exact not_lt_of_ge (decreases g params detours J (physical_link g params detours inc ready)) up
    have ab : a≤b := le_of_not_gt (fun h => absent (.inr (.inr h)))
    have isnComparable : params.comparable*a<b := by
      by_contra! fit
      apply absent
      apply Or.inr; apply Or.inl
      exact decide_eq_true ⟨apos,apos.trans_le ab,ab.trans (le_mul_of_one_le_left zero_le cmp.le),fit⟩
    have lip := NativeShortestDependencies.radius_le_of_edge g inc.reverse
    rw [←radialRadius_eq,←radialRadius_eq] at lip
    have hm : (params.comparable:ℝ)*a<b := by exact_mod_cast isnComparable
    have rl : (b:ℝ)≤a+w := by exact_mod_cast lip
    have rest : (a:ℝ)*((params.comparable:ℝ)-1)≤w := by linarith
    have divisor : 0<(params.comparable:ℝ)-1 := by linarith
    calc
      _ ≤ (w:ℝ)/((params.comparable:ℝ)-1) := (le_div_iff₀ divisor).mpr rest
      _ = (1/((params.comparable:ℝ)-1))*w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right gChi wpos

abbrev host (g : HardeningPipeline.Geometry es p) (x : Fin n) := ((NativeRoles.table g).get x).host

structure Step (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (dist : Fin n → ℝ≥0) (x y : Fin n) (w c : ℝ≥0) : Prop where
  wordRow : NativeProtectedWords.Step g dist x y w c
  radial : (∃ id,Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y ∧
      detours.get id≤params.eta*distance (NativeRoles.table g) x y w) ∨ x=host g y ∧ 0<radialRadius g y

def Named (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J : Fin n → ℝ≥0) : Prop :=
  ∀ (id : Fin m) (x y : Fin n) (w : ℝ≥0),
    Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y →
    detours.get id≤params.eta*distance (NativeRoles.table g) x y w →
    J (host g y)≤J (host g x)+(distance (NativeRoles.table g) x y w+detours.get id)

private theorem consultation (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (y : Fin n) (positive : 0<radialRadius g y) :
    Directed (net g params detours) y (host g y) := by
  let cache := NativeRoles.table g
  let e : Link n m := ⟨y,host g y,radialRadius g y+radialRadius g y,.host y⟩
  have soft : (cache.get y).hard=false := by
    cases hard : (cache.get y).hard with
    | false => rfl
    | true => exact (ne_of_gt positive (NativeDelays.hard_radius_zero g y hard)).elim
  have chosen : NativeRadialEnvelope.consult cache y=some e := by
    simp [NativeRadialEnvelope.consult,soft,e,cache,radialRadius]
  exact ⟨e,List.mem_append_right _ (List.mem_filterMap.mpr ⟨y,List.mem_finRange _,chosen⟩),rfl,rfl⟩

theorem Step.support (g : HardeningPipeline.Geometry es p) {dist : Fin n → ℝ≥0} {x y w c}
    (h : NativeProtectedWords.Step g dist x y w c) :
    c=distance (NativeRoles.table g) x y w := by
  cases h with
  | internal edge _ _ _ _ | external edge _ _ _ _ =>
    unfold distance
    rw [show ((NativeRoles.table g).get x).radius=NativeShortestDependencies.radius g x from radialRadius_eq g x,
      show ((NativeRoles.table g).get y).radius=NativeShortestDependencies.radius g y from radialRadius_eq g y]
    ring
  | @hook y _ _ =>
    have hard := (NativeRoles.host_sound g y).1
    unfold distance
    rw [NativeRadialEnvelope.hard_radius g _ hard,zero_add,
      show ((NativeRoles.table g).get y).radius=NativeShortestDependencies.radius g y from radialRadius_eq g y]
    rfl

theorem Step.radius (g : HardeningPipeline.Geometry es p) {dist : Fin n → ℝ≥0} {x y w c}
    (h : NativeProtectedWords.Step g dist x y w c) :
    radialRadius g y≤radialRadius g x+w := by
  rw [radialRadius_eq,radialRadius_eq]
  cases h with
  | internal edge _ _ _ _ | external edge _ _ _ _ =>
    exact NativeShortestDependencies.radius_le_of_edge g edge.reverse
  | hook => exact le_add_of_nonneg_left zero_le

theorem Step.lipschitz (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0) (named : Named g params detours J)
    {dist : Fin n → ℝ≥0} {x y w c} (row : Step g params detours dist x y w c) :
    J (host g y)≤J (host g x)+(1+params.eta)*c := by
  rcases row.radial with ⟨id,inc,cutoff⟩ | ⟨eq,_⟩
  · rw [Step.support g row.wordRow,add_mul,one_mul]
    exact (named id x y w inc cutoff).trans (add_le_add_right (add_le_add_right cutoff _) _)
  · have self : host g (host g y)=host g y :=
      NativeRadialEnvelope.hard_host_self g positive _ (NativeRoles.host_sound g y).1
    rw [eq,self]
    exact le_add_of_nonneg_right zero_le

structure Margin (params : Parameters) (chi : ℝ) : Prop where
  nonneg : 0≤chi
  strong : 0<params.strong
  compare : 1<params.comparable
  strong_margin : 1/(params.strong:ℝ)≤chi
  compare_margin : 1/((params.comparable:ℝ)-1)≤chi
  small : chi≤1/24

def marginValue (params : Parameters) : ℝ :=
  max (1/(params.strong:ℝ)) (1/((params.comparable:ℝ)-1))

theorem canonical_margin (params : Parameters) (strong : (24:ℝ≥0)≤params.strong)
    (cmp : (25:ℝ≥0)≤params.comparable) : Margin params (marginValue params) := by
  have sg : (24:ℝ)≤params.strong := by exact_mod_cast strong
  have cg : (25:ℝ)≤params.comparable := by exact_mod_cast cmp
  have denom : (24:ℝ)≤(params.comparable:ℝ)-1 := by linarith
  have oneNonneg : (0:ℝ)≤1 := by norm_num
  refine ⟨?_,lt_of_lt_of_le (by norm_num) strong,lt_of_lt_of_le (by norm_num) cmp,le_max_left _ _,le_max_right _ _,?_⟩
  · exact (div_nonneg oneNonneg (by linarith : (0:ℝ)≤params.strong)).trans (le_max_left _ _)
  · exact max_le (div_le_div_of_nonneg_left oneNonneg (by norm_num) sg)
      (div_le_div_of_nonneg_left oneNonneg (by norm_num) denom)

theorem Step.left_margin (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J : Fin n → ℝ≥0) {chi : ℝ} (margin : Margin params chi)
    {dist : Fin n → ℝ≥0} {x y w c} (row : Step g params detours dist x y w c)
    (up : (Z g params detours J).get x<(Z g params detours J).get y) : (radialRadius g x:ℝ)≤chi*w := by
  rcases row.radial with ⟨id,inc,cutoff⟩ | ⟨eq,_⟩
  · exact endpoint_small g params detours J chi margin.nonneg margin.strong margin.compare
      margin.strong_margin margin.compare_margin inc cutoff up
  · rw [eq,show radialRadius g (host g y)=0 from NativeRadialEnvelope.hard_radius g _ (NativeRoles.host_sound g y).1,
      NNReal.coe_zero]
    exact mul_nonneg margin.nonneg w.coe_nonneg

theorem Step.right_margin (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J : Fin n → ℝ≥0) {chi : ℝ} (margin : Margin params chi)
    {dist : Fin n → ℝ≥0} {x y w c} (row : Step g params detours dist x y w c)
    (down : (Z g params detours J).get y<(Z g params detours J).get x) : (radialRadius g y:ℝ)≤chi*w := by
  rcases row.radial with ⟨id,inc,cutoff⟩ | ⟨eq,positive⟩
  · have symm : distance (NativeRoles.table g) y x w=distance (NativeRoles.table g) x y w := by
      unfold distance; ring
    exact endpoint_small g params detours J chi margin.nonneg margin.strong margin.compare
      margin.strong_margin margin.compare_margin inc.reverse (by simpa only [symm] using cutoff) down
  · rw [eq] at down
    exact False.elim (not_lt_of_ge (decreases g params detours J (consultation g params detours y positive)) down)

def sumFrom (price : Nat → ℝ≥0) (start : Nat) : Nat → ℝ≥0
  | 0 => 0
  | len+1 => price start+sumFrom price (start+1) len

theorem sumFrom_add (price : Nat → ℝ≥0) (start i j : Nat) :
    sumFrom price start (i+j)=sumFrom price start i+sumFrom price (start+i) j := by
  induction i generalizing start with
  | zero => simp [sumFrom]
  | succ i ih =>
    rw [show i+1+j=(i+j)+1 by omega,sumFrom,sumFrom,ih]
    simp only [add_assoc,Nat.add_comm 1 i]

theorem sumFrom_prefix (price : Nat → ℝ≥0) (start : Nat) {i j : Nat} (le : i≤j) :
    sumFrom price start i≤sumFrom price start j := by
  rw [←Nat.add_sub_of_le le,sumFrom_add]
  exact le_add_of_nonneg_right zero_le

theorem sumFrom_first (price : Nat → ℝ≥0) (start : Nat) {len : Nat} (pos : 0<len) :
    price start≤sumFrom price start len := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact le_add_of_nonneg_right zero_le

theorem sumFrom_last (price : Nat → ℝ≥0) {x y : Nat} (pos : x<y) :
    price (y-1)≤sumFrom price x (y-x) := by
  rw [show y-x=(y-x-1)+1 by omega,sumFrom_add,show x+(y-x-1)=y-1 by omega,sumFrom, sumFrom,add_zero]
  exact le_add_of_nonneg_left zero_le

theorem takeWord (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (dist : Fin n → ℝ≥0) (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : ∀ i<last,Step g params detours dist (site i) (site (i+1)) (w i) (c i))
    (x len : Nat) (ends : x+len≤last) : NativeProtectedWords.Word g dist (site x) (site (x+len))
      (sumFrom w x len) (sumFrom c x len) := by
  induction len generalizing x with
  | zero => exact .nil _
  | succ len ih =>
    rw [show x+(len+1)=x+1+len by omega,sumFrom,sumFrom]
    exact .cons (rows x (by omega)).wordRow (ih (x+1) (by omega))

theorem takeRadius (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (dist : Fin n → ℝ≥0) (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : ∀ i<last,Step g params detours dist (site i) (site (i+1)) (w i) (c i))
    (x len : Nat) (ends : x+len≤last) :
    radialRadius g (site (x+len))≤radialRadius g (site x)+sumFrom w x len := by
  induction len generalizing x with
  | zero => simp [sumFrom]
  | succ len ih =>
    rw [show x+(len+1)=x+1+len by omega,sumFrom,←add_assoc]
    exact (ih (x+1) (by omega)).trans (add_le_add_left (Step.radius g (rows x (by omega)).wordRow) _)

theorem takeLipschitz (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0) (named : Named g params detours J)
    (dist : Fin n → ℝ≥0) (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : ∀ i<last,Step g params detours dist (site i) (site (i+1)) (w i) (c i))
    (x len : Nat) (ends : x+len≤last) :
    J (host g (site (x+len)))≤J (host g (site x))+(1+params.eta)*sumFrom c x len := by
  induction len generalizing x with
  | zero => simp [sumFrom]
  | succ len ih =>
    rw [show x+(len+1)=x+1+len by omega,sumFrom,mul_add,←add_assoc]
    exact (ih (x+1) (by omega)).trans
      (add_le_add_left (Step.lipschitz g positive params detours J named (rows x (by omega))) _)

theorem host_telescope (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0)
    (metric : ∀ x,OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s x (dist x))
    {x y : Fin n} {V S : ℝ≥0} (word : NativeProtectedWords.Word g dist x y V S) :
    (V:ℝ)≤3*((dist (host g y):ℝ)-dist (host g x))+5*(radialRadius g y:ℝ)+radialRadius g x := by
  have left := (metric (host g x)).2 _
    ((metric x).1.append (HostReference.reverse_walk (NativeRoles.host_sound g x).2))
  have right := (metric y).2 _ ((metric (host g y)).1.append (NativeRoles.host_sound g y).2)
  have L : (dist (host g x):ℝ)≤dist x+radialRadius g x := by exact_mod_cast left
  have R : (dist y:ℝ)≤dist (host g y)+radialRadius g y := by exact_mod_cast right
  have cap := word.telescope g dist
  simp only [NativeShortestDependencies.height,Protected.potential,Protected.triple,Protected.twice,
    ←radialRadius_eq] at cap
  have calcR :
      (dist x:ℝ)+dist x+dist x+((radialRadius g x:ℝ)+radialRadius g x)+V≤
        (dist y:ℝ)+dist y+dist y+((radialRadius g y:ℝ)+radialRadius g y) := by exact_mod_cast cap
  linarith

theorem seed_lower (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (J : Fin n → ℝ≥0) (x : Fin n) : J (host g x)≤(Z g params detours J).get x := by
  have lower := (NativeRadialEnvelope.envelope_exact (HardeningPipeline.edges es) (NativeRoles.table g)
    params detours J (NativeShellBudgets.baseTable (NativeRoles.table g)) x).2.2 x (.nil _)
  rw [NativeRadialEnvelope.seeds_get] at lower
  exact (le_add_of_nonneg_right zero_le).trans lower

/-- The owner-change inequality is precisely the contribution of the two
endpoint owner arms and the paid pivot detours. -/
def OwnerChange (g : HardeningPipeline.Geometry es p) (params : Parameters) (dist J : Fin n → ℝ≥0)
    (site : Nat → Fin n) (c : Nat → ℝ≥0) (last : Nat) : Prop :=
  ∀ x y, x≤y → y≤last →
    (dist (host g (site y)):ℝ)-dist (host g (site x)) ≤
      (J (host g (site x)):ℝ)+J (host g (site y))+(params.eta:ℝ)*sumFrom c x (y-x)

def PivotDetours (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (owner : Fin n → Fin n) : Prop :=
  ∀ (id : Fin m) (x y : Fin n) (w : ℝ≥0),
    Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y →
    detours.get id≤params.eta*distance (NativeRoles.table g) x y w →
    ∃ paid,OriginalOutput.OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (owner (host g x)) (owner (host g y)) paid ∧ paid≤detours.get id

theorem Step.pivot (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) (owner : Fin n → Fin n)
    (paid : PivotDetours g params detours owner)
    {dist : Fin n → ℝ≥0} {x y w c} (row : Step g params detours dist x y w c) :
    ∃ cost,OriginalOutput.OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (owner (host g x)) (owner (host g y)) cost ∧ cost≤params.eta*c := by
  rcases row.radial with ⟨id,inc,cutoff⟩ | ⟨eq,_⟩
  · obtain ⟨actual,path,le⟩ := paid id x y w inc cutoff
    exact ⟨actual,path,le.trans (by simpa only [Step.support g row.wordRow] using cutoff)⟩
  · have self : host g (host g y)=host g y :=
      NativeRadialEnvelope.hard_host_self g positive _ (NativeRoles.host_sound g y).1
    rw [eq,self]
    exact ⟨0,.nil,zero_le⟩

/-- Actual owner-arm walks and a paid pivot detour at each row give
the owner-change inequality for every contiguous portion. -/
theorem owner_change_of_paths (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0) (owner : Fin n → Fin n)
    (paid : PivotDetours g params detours owner)
    (arm : ∀ v,∃ cost,OriginalOutput.OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (host g v) (owner (host g v)) cost ∧ cost≤J (host g v))
    (dist : Fin n → ℝ≥0)
    (metric : ∀ x,OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s x (dist x))
    (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : ∀ i<last,Step g params detours dist (site i) (site (i+1)) (w i) (c i)) :
    OwnerChange g params dist J site c last := by
  have join (x len : Nat) (bounded : x+len≤last) :
      ∃ cost,OriginalOutput.OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
        (owner (host g (site x))) (owner (host g (site (x+len)))) cost ∧ cost≤params.eta*sumFrom c x len := by
    induction len generalizing x with
    | zero => exact ⟨0,.nil,zero_le⟩
    | succ len ih =>
      obtain ⟨a,left,leftCost⟩ := Step.pivot g positive params detours owner paid (rows x (by omega))
      obtain ⟨b,right,rightCost⟩ := ih (x+1) (by omega)
      rw [show x+(len+1)=x+1+len by omega,sumFrom,mul_add]
      exact ⟨a+b,left.append right,add_le_add leftCost rightCost⟩
  intro x y ordered ending
  obtain ⟨mid,detour,midCost⟩ := join x (y-x) (by omega)
  rw [Nat.add_sub_of_le ordered] at detour
  obtain ⟨a,left,ac⟩ := arm (site x)
  obtain ⟨b,right,bc⟩ := arm (site y)
  have shortest := (metric (host g (site y))).2 _
    (((metric (host g (site x))).1.append (left.append detour)).append (HostReference.reverse_walk right))
  have A : (a:ℝ)≤J (host g (site x)) := by exact_mod_cast ac
  have B : (b:ℝ)≤J (host g (site y)) := by exact_mod_cast bc
  have M : (mid:ℝ)≤(params.eta:ℝ)*sumFrom c x (y-x) := by exact_mod_cast midCost
  have path : (dist (host g (site y)):ℝ)≤dist (host g (site x))+(a+mid)+b := by exact_mod_cast shortest
  linarith

/-- Every contiguous radial subword has no large interior peak in the
computed abstract envelope. The exact directed maxima are also used when
excluding weak first and last steps. -/
theorem abstract_no_peak (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0) (named : Named g params detours J)
    (dist : Fin n → ℝ≥0)
    (metric : ∀ x,OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s x (dist x))
    (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last t : Nat}
    (rows : ∀ i<last,Step g params detours dist (site i) (site (i+1)) (w i) (c i))
    (owners : OwnerChange g params dist J site c last)
    (size : NativeProtectedWords.BodyLimit g t) (tpos : 1≤t) (smallEta : (params.eta:ℝ)*(12*(t:ℝ))≤3/64)
    {chi : ℝ} (margin : Margin params chi) {F : ℝ≥0}
    (point : ∀ x,(Z g params detours J).get x≤J (host g x)+F*radialRadius g x) :
    MultiGrid.NoPeak (fun i => ((Z g params detours J).get (site i):ℝ))
      (factor (12*(t:ℝ)) params.eta chi F) last := by
  let z := fun i => ((Z g params detours J).get (site i):ℝ)
  let C := 12*(t:ℝ)
  have Cpos : 0≤C := by dsimp [C]; positivity
  have ηpos : (0:ℝ)≤params.eta := params.eta.coe_nonneg
  have Fpos : (0:ℝ)≤F := F.coe_nonneg
  intro a b d ab bd ends
  let E := max (z a) (z d)
  have Epos : 0≤E := (show 0≤z a from ((Z g params detours J).get (site a)).coe_nonneg).trans (le_max_left _ _)
  by_cases peak : z b≤E
  · exact peak.trans (le_mul_of_one_le_left Epos (factor_one Cpos ηpos margin.nonneg Fpos))
  obtain ⟨x,y,ax,xb,byy,yd,left,up,down,right⟩ := trim ab bd (le_max_left (z a) (z d))
    (lt_of_not_ge peak) (le_max_right (z a) (z d))
  have xy : x≤y := by omega
  have yl : y≤last := yd.trans ends
  have word : NativeProtectedWords.Word g dist (site x) (site y) (sumFrom w x (y-x)) (sumFrom c x (y-x)) := by
    simpa only [Nat.add_sub_of_le xy] using takeWord g params detours dist site w c rows x (y-x) (by omega)
  let V := sumFrom w x (y-x)
  let S := sumFrom c x (y-x)
  let rs := radialRadius g (site x)
  let re := radialRadius g (site y)
  have rise : (Z g params detours J).get (site x)<(Z g params detours J).get (site (x+1)) := by
    exact_mod_cast (left.trans_lt up)
  have fall : (Z g params detours J).get (site y)<(Z g params detours J).get (site (y-1)) := by
    exact_mod_cast (right.trans_lt down)
  have mleft := Step.left_margin g params detours J margin (rows x (by omega)) rise
  have mright := Step.right_margin g params detours J margin (rows (y-1) (by omega))
    (by simpa only [show y-1+1=y by omega] using fall)
  rw [show y-1+1=y by omega] at mright
  have xcap : (rs:ℝ)≤chi*V := mleft.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast sumFrom_first w x (show 0<y-x by omega)) margin.nonneg)
  have ycap : (re:ℝ)≤chi*V := mright.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast sumFrom_last w (show x<y by omega)) margin.nonneg)
  have paid := word.support_le g dist tpos size
  rw [←radialRadius_eq] at paid
  have nearly : (S:ℝ)≤C*((V:ℝ)+rs) := by
    have real := NNReal.coe_le_coe.mpr paid
    push_cast at real
    exact real
  have support : (S:ℝ)≤C*((V:ℝ)+rs+re) :=
    nearly.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right re.coe_nonneg) Cpos)
  have Js : (J (host g (site x)):ℝ)≤E :=
    (show (J (host g (site x)):ℝ)≤z x from by exact_mod_cast seed_lower g params detours J (site x)).trans left
  have Je : (J (host g (site y)):ℝ)≤E :=
    (show (J (host g (site y)):ℝ)≤z y from by exact_mod_cast seed_lower g params detours J (site y)).trans right
  have delta := owners x y xy yl
  have bridge : (dist (host g (site y)):ℝ)-dist (host g (site x))≤2*E+params.eta*S :=
    delta.trans (by linarith only [Js,Je])
  have tel := host_telescope g dist metric word
  have short : (V:ℝ)≤12*E :=
    length_bound V.coe_nonneg ηpos Cpos margin.small smallEta xcap ycap support bridge tel
  let S₀ := sumFrom c x (b-x)
  have pre : (S₀:ℝ)≤S := by exact_mod_cast sumFrom_prefix c x (show b-x≤y-x by omega)
  have changeJ := takeLipschitz g positive params detours J named dist site w c rows x (b-x) (by omega)
  rw [Nat.add_sub_of_le xb.le] at changeJ
  have inc : (J (host g (site b)):ℝ)≤J (host g (site x))+(1+params.eta)*S₀ := by exact_mod_cast changeJ
  have changeR := takeRadius g params detours dist site w c rows x (b-x) (by omega)
  rw [Nat.add_sub_of_le xb.le] at changeR
  have len := sumFrom_prefix w x (show b-x≤y-x by omega)
  have rad : (radialRadius g (site b):ℝ)≤rs+V := by exact_mod_cast changeR.trans (add_le_add_right len _)
  have zle : z b≤(J (host g (site b)):ℝ)+F*radialRadius g (site b) := by exact_mod_cast point (site b)
  exact interior_bound ηpos margin.nonneg Cpos Fpos xcap ycap short support pre Js inc rad zle

/-- The no-peak guarantee transfers on each vertex to the envelope actually
returned by the native SCC budget compiler. -/
theorem compiled_no_peak (g : HardeningPipeline.Geometry es p) (positive : ∀ i,0<(es i).cost)
    (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0) (named : Named g params detours J)
    (D P : ℝ≥0) (oneD : 1≤D) (A r0 : Vector ℝ≥0 n)
    (arms : ∀ q,J q≤A.get q ∧ A.get q≤D*J q)
    (dist : Fin n → ℝ≥0)
    (metric : ∀ x,OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s x (dist x))
    (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last t : Nat}
    (rows : ∀ i<last,Step g params detours dist (site i) (site (i+1)) (w i) (c i))
    (owners : OwnerChange g params dist J site c last)
    (size : NativeProtectedWords.BodyLimit g t) (tpos : 1≤t) (smallEta : (params.eta:ℝ)*(12*(t:ℝ))≤3/64)
    {chi : ℝ} (margin : Margin params chi)
    (base : ∀ x,(NativeShellBudgets.baseTable (NativeRoles.table g)).get x≤radialRadius g x)
    (attenuation : ∀ x y,Path (Directed (net g params detours)) x y →
      ∃ c,SupportWalk (net g params detours) x y c ∧ c≤P*radialRadius g x) :
    let out := NativeRadialSCC.compileBudgets g params detours A r0 D
    let F := (2+params.eta)*P+1
    MultiGrid.NoPeak (fun x => (out.prices.envelope.get (site x):ℝ))
      ((D:ℝ)*factor (12*(t:ℝ)) (params.eta:ℝ) chi (F:ℝ)) last := by
  intro out F
  let cache := NativeRoles.table g
  let f := NativeShellBudgets.baseTable cache
  let edges := HardeningPipeline.edges es
  have lipschitz : ∀ e∈net g params detours,
      J (host g e.head)≤J (host g e.tail)+(1+params.eta)*e.support := by
    intro e inside
    apply NativeRadialEnvelope.named_lipschitz g positive params detours J _ inside
    intro id x y incidence radial
    exact named id x y _ incidence radial
  have point (x : Fin n) : (Z g params detours J).get x≤J (host g x)+F*radialRadius g x :=
    (NativeRadialEnvelope.enclosure g params detours J J f 1 P le_rfl
      (fun _ => ⟨le_rfl,by simp⟩) base lipschitz attenuation x).2.1
  have abstract := abstract_no_peak g positive params detours J named dist metric site w c
    rows owners size tpos smallEta margin point
  have read (v : Fin n) : out.prices.envelope.get v=(Z g params detours A.get).get v := by
    change (NativeRadialSCC.compileBudgets g params detours A r0 D).prices.envelope.get v=_
    rw [NativeRadialSCC.compile_agrees]
    rfl
  have approx (v : Fin n) :
      (Z g params detours J).get v≤out.prices.envelope.get v ∧ out.prices.envelope.get v≤D*(Z g params detours J).get v := by
    rw [read]
    exact NativeRadialEnvelope.sandwiched edges cache params detours J A.get f D oneD arms v
  have one := factor_one (C:=12*(t:ℝ)) (eta:=params.eta) (F:=F)
    (by positivity) params.eta.coe_nonneg margin.nonneg F.coe_nonneg
  apply transfer D.coe_nonneg ((show (0:ℝ)≤1 by norm_num).trans one) _ _ abstract
  · intro x _
    exact_mod_cast (approx (site x)).1
  · intro x _
    exact_mod_cast (approx (site x)).2

section Native

variable (p : OriginalMarks.Prepared es s k) (positive : ∀ i,0<(es i).cost)
  (hk : 0<k) (d : Nat) (hd : 0<d) (G H M : ℝ≥0) (H₀ : ℝ) (scale : ℝ≥0 → ℝ≥0)

set_option quotPrecheck false
set_option maxHeartbeats 2000000
local notation "geom" => HardeningPipeline.geometry p positive hk d hd G H M scale
local notation "input" => NativeGrouping.hardeningInput (HardeningPipeline.edges es) (geom).stage.old.label k d hd G H M H₀

theorem native_no_peak (cn : (input).Constants) (large : 512≤H₀)
    (ratio : ∀ q, (scale q : ℝ)=(q : ℝ)/(2*H₀))
    (params : Parameters) (detours : Vector ℝ≥0 m) (J : Fin n → ℝ≥0) (named : Named geom params detours J)
    (strong : (24:ℝ≥0)≤params.strong) (strongCap : params.strong≤G)
    (comparability : (25:ℝ≥0)≤params.comparable) (compareCap : (params.comparable:ℝ)≤H₀)
    (smallEta : (params.eta:ℝ)*(12*((2*d:Nat):ℝ))≤3/64)
    (D : ℝ≥0) (one : 1≤D) (A r0 : Vector ℝ≥0 n) (arms : ∀ q,J q≤A.get q ∧ A.get q≤D*J q)
    (dist : Fin n → ℝ≥0)
    (metric : ∀ x,OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s x (dist x))
    (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : ∀ i<last,Step geom params detours dist (site i) (site (i+1)) (w i) (c i))
    (owners : OwnerChange geom params dist J site c last) :
    let out := NativeRadialSCC.compileBudgets geom params detours A r0 D
    let F := (2+params.eta)*NativeRadialAttenuation.pathFactor d params+1
    MultiGrid.NoPeak (fun x => (out.prices.envelope.get (site x):ℝ)) (200*(D:ℝ)*(F:ℝ)) last := by
  intro out F
  have margin := canonical_margin params strong comparability
  have tpos : 1≤2*d := by omega
  have size : NativeProtectedWords.BodyLimit geom (2*d) :=
    fun i => (HardeningPipeline.geometry_body_size p positive hk d hd G H M H₀ scale i).le
  have base (v : Fin n) : (NativeShellBudgets.baseTable (NativeRoles.table geom)).get v≤radialRadius geom v := by
    exact_mod_cast (NativeShellBudgets.geometry_base_bounds p positive hk d hd G H M H₀ scale ratio large v cn).2.2
  let P := NativeRadialAttenuation.pathFactor d params
  have atten : ∀ x y,Path (Directed (net geom params detours)) x y →
      ∃ c,SupportWalk (net geom params detours) x y c ∧ c≤P*radialRadius geom x := by
    intro x y reach
    exact NativeRadialAttenuation.attenuation p positive hk d hd G H M H₀ scale cn (by linarith)
      params margin.compare.le compareCap strongCap detours reach
  have peak := compiled_no_peak geom positive params detours J named D P one A r0 arms dist metric site w c
    rows owners size tpos smallEta margin base atten
  have wide : ((2*d:Nat):ℝ≥0)≤F := by
    have gain : (1:ℝ≥0)≤4*max 2 (params.strong+1) :=
      (show (1:ℝ≥0)≤4*2 by norm_num).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
    have pale : ((2*d:Nat):ℝ≥0)≤(4*max 2 (params.strong+1))*((2*d:Nat):ℝ≥0) :=
      le_mul_of_one_le_left zero_le gain
    have vol : ((2*d:Nat):ℝ≥0)≤P := pale.trans (le_mul_of_one_le_right zero_le (one_le_pow₀ margin.compare.le))
    have stretch : (1:ℝ≥0)≤2+params.eta := (by norm_num : (1:ℝ≥0)≤2).trans (le_add_of_nonneg_right zero_le)
    exact vol.trans ((le_mul_of_one_le_left zero_le stretch).trans (le_add_of_nonneg_right zero_le))
  have bounds := factor_bound (t:=((2*d:Nat):ℝ)) (eta:=params.eta) (chi:=marginValue params) (F:=F)
    (by exact_mod_cast tpos) params.eta.coe_nonneg margin.nonneg smallEta margin.small (by exact_mod_cast wide)
  intro a b c ab bc ends
  apply (peak a b c ab bc ends).trans
  have e : 0≤max (out.prices.envelope.get (site a):ℝ) (out.prices.envelope.get (site c):ℝ) :=
    (out.prices.envelope.get (site a)).coe_nonneg.trans (le_max_left _ _)
  have constant := mul_le_mul_of_nonneg_left bounds D.coe_nonneg
  have scaleEq : (D:ℝ)*(200*(F:ℝ))=200*(D:ℝ)*F := by ring
  rw [scaleEq] at constant
  exact mul_le_mul_of_nonneg_right constant e

end Native

end

end UndirectedSSSP.RadialWidePeak
