import NativeRoundedWide
import NativeRadialCompiler
import NativeBaseForest
import LocalWords

/-! Wide-shell row identifiers name individual typed operations and native
host hooks. Classify the two kinds of macro by their physical detour and
the computed stem prices. Each surviving radial segment uses the actual
SCC envelope as its shell coordinate. -/

noncomputable section
namespace UndirectedSSSP.NativeWideRows
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (prepared geometry positive)
open NativeRadialCompiler (parameters half radial budgets distortion detours)
open NativeDemandWords (Request Selected length support)
open NativeRoles (Address)
open LocalArms (Uses)
open OriginalOutput (IsDistance)
open NativeSelectedPaths (graph)

def exponent (n : Nat) := 40+7*(parameters n).block

theorem rounded_factor_bound (n : Nat) :
    let p := parameters n
    let r := radial n
    let F := (2+r.eta)*NativeRadialAttenuation.pathFactor p.half r+1
    400*(distortion n:ℝ)*(F:ℝ) ≤ (2:ℝ)^exponent n := by
  let t := (parameters n).block
  have pos : 1≤t := (parameters n).blockPositive
  have realpos : (1:ℝ) ≤ t := by exact_mod_cast pos
  have d : 2*(parameters n).half=t := NativeRadialCompiler.half_block n
  have eta : ((radial n).eta:ℝ)≤1 := by
    change ((1/(256*((2*half n:Nat):ℝ≥0)):ℝ≥0):ℝ)≤1
    rw [show 2*half n=t from d]
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have small : (t:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=t)))
  let p := parameters n
  let r := radial n
  have path : (NativeRadialAttenuation.pathFactor p.half r:ℝ) = 16777220*(t:ℝ)*(2:ℝ)^(5*t) := by
    unfold NativeRadialAttenuation.pathFactor
    push_cast
    rw [show 2*p.half=t from d]
    norm_num [r,radial,parameters, pow_mul]
    exact_mod_cast d
  have amp : (2+(r.eta:ℝ))*(NativeRadialAttenuation.pathFactor p.half r:ℝ)+1 ≤
      50331661*((2:ℝ)^t*(2:ℝ)^(5*t)) := by
    rw [path]
    have ht : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
    have ht5 : (1:ℝ) ≤ 2^(5*t) := one_le_pow₀ (by norm_num)
    have hu := mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ)≤2^(5*t))
    have base : (1:ℝ)≤2^t*2^(5*t) := one_le_mul_of_one_le_of_one_le ht ht5
    calc
      _ ≤ 3*(16777220*(t:ℝ)*2^(5*t))+1 := by gcongr; linarith
      _ ≤ _ := by nlinarith
  dsimp only
  push_cast
  change 400*(3*(t:ℝ)+1)*((2+(r.eta:ℝ))*(NativeRadialAttenuation.pathFactor p.half r:ℝ)+1) ≤ _
  have dd : 3*(t:ℝ)+1 ≤ 4*(2:ℝ)^t := by linarith
  calc
    _ ≤ 400*(4*(2:ℝ)^t)*(50331661*(2^t*2^(5*t))) := by gcongr
    _ ≤ 2^40 * ((2:ℝ)^t*(2^t*2^(5*t))) := by
      have c : (400*4*50331661:ℝ)≤2^40 := by norm_num
      convert mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ)≤2^t*(2^t*2^(5*t))) using 1; ring
    _ = _ := by rw [←pow_add,←pow_add,←pow_add]; congr 1; unfold exponent; dsimp [t]; omega

theorem factor_bound (n : Nat) :
    let p := parameters n
    let r := radial n
    let F := (2+r.eta)*NativeRadialAttenuation.pathFactor p.half r+1
    200*(distortion n:ℝ)*(F:ℝ) ≤ (2:ℝ)^exponent n := by
  exact (show 200*(distortion n:ℝ)*_≤400*(distortion n:ℝ)*_ by gcongr; norm_num).trans (rounded_factor_bound n)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P

abbrev demands := NativeBaseForest.demands G (P).guard

theorem size : (demands q).length ≤ 64*q.packed.size+N :=
  NativeBaseForest.demand_volume G (P).guard

abbrev Id := Fin (demands q).length

def entries := (demands q).toArray.toVector

def physicalSite {hcount : Nat} (i : Fin (8*hcount)) : Fin hcount := ⟨i.val/8,by have h := i.isLt; omega⟩
theorem physical_site {hcount : Nat} (a : Address hcount) : physicalSite a.index = a.site := by
  apply Fin.ext; change (8*a.site.val+a.role.slot.val)/8=a.site.val
  have h := a.role.slot.isLt
  omega

inductive Kind where
  | paidMacro | stemMacro | radial
  deriving DecidableEq

def classify (e : Request q.numerical) : Kind :=
  match e with
  | .host _ => .radial
  | .original _ op =>
    let cost := (detours q).get op.id
    let w := NativeRoleWords.weight q.numerical op
    let span := NativeRadialEnvelope.distance (NativeRoles.table G) op.tail.site op.head.site w
    if (radial N).eta*span < cost then .paidMacro
    else if ((budgets q).sites.get op.tail.site).X+((budgets q).sites.get op.head.site).X < cost then .stemMacro
    else .radial

def outerPrice (C : ℝ≥0) (e : Request q.numerical) : ℝ≥0 :=
  match e with
  | .host wake => 2*((NativeRoles.table G).get wake.guest).radius
  | .original _ op =>
    let cost := (detours q).get op.id
    let w := NativeRoleWords.weight q.numerical op
    let span := NativeRadialEnvelope.distance (NativeRoles.table G) op.tail.site op.head.site w
    let stem := ((budgets q).sites.get op.tail.site).X+((budgets q).sites.get op.head.site).X
    match classify q e with
    | .paidMacro => C*span
    | .stemMacro => 4*cost
    | .radial => min (C*span) (C*stem+cost)

def edges (C : ℝ≥0) : OriginalSSSP.Edges (8*N) (demands q).length :=
  (entries q).map (fun e => ⟨e.tail.index,e.head.index,outerPrice q C e⟩)

def macroRow (i : Id q) := decide (classify q ((entries q).get i) ≠ .radial)

def mesh (C : ℝ≥0) :=
  let rounded := NativeRoundedWide.data q
  NativeGrid.mesh (edges q C) (fun i => (rounded.get (physicalSite i)).1) (macroRow q)
    (exponent N) (by unfold exponent; omega)

theorem mesh_names (C : ℝ≥0) : LocalPlacement.NamesNear (edges q C) (mesh q C) (macroRow q) :=
  NativeGrid.names (edges q C) (fun i => NativeRoundedWide.W q (physicalSite i)) (macroRow q) (exponent N) (by unfold exponent; omega)

set_option maxHeartbeats 1200000 in
theorem radial_step (dist : Fin N → ℝ≥0) (ε : ℝ) (e : Request q.numerical)
    (selected : Selected G dist (P).guard e) (cheap : classify q e = .radial) :
    RadialWidePeak.Step G (radial N) (detours q) dist e.tail.site e.head.site
      (length G e) (support G ε (P).guard e) := by
  constructor
  · apply NativeDemandWords.physical_step G dist ε (P).guard _ selected
    intro op tight
    exact NativeGeometryWords.tight_step (prepared q P) (positive q) (P).blockPositive
      (P).half (P).halfPositive (P).candidate (P).comparable (P).guard (P).envelopeDenominator (P).floor
      (by norm_num [parameters]) (by intro u; simp [parameters]; norm_num)
      (NativeRadialCompiler.guard_constants q) dist op.original tight
  · cases e with
    | host wake =>
      have mem : wake ∈ NativeRoles.wakes (NativeRoles.table G) := selected.1
      have pos : 0 < NativeShortestDependencies.radius G wake.guest := selected.2.1
      exact .inr ⟨NativeDemandWords.actual_host G (w:=wake) mem,(RadialWidePeak.radialRadius_eq G wake.guest).symm ▸ pos⟩
    | original ordinal op =>
      refine .inl ⟨op.id,op.original,?_⟩
      change (detours q).get op.id ≤ (radial N).eta * NativeRadialEnvelope.distance
        (NativeRoles.table G) op.tail.site op.head.site (NativeRoleWords.weight q.numerical op)
      by_contra! expensive
      unfold classify at cheap
      dsimp only at cheap
      rw [ite_eq_left expensive] at cheap
      contradiction

/-- The two passes of the wide planner and its macro restarts preserve
the identifiers of a forward selected demand sequence. -/
theorem emitted (C : ℝ≥0) (dist : Fin N → ℝ≥0)
    (metric : ∀ v, IsDistance (graph q.numerical) q.source v (dist v))
    (v : Nat → Address N) (id : Nat → Id q) (last : Nat)
    (steps : ∀ i<last, let e := (entries q).get (id i)
      e.tail=v i ∧ e.head=v (i+1) ∧ Selected G dist (P).guard e) :
    LocalWords.Emits (edges q C) (mesh q C) (macroRow q) (fun i => (v i).index) id 0 last := by
  let points (i : Nat) := (v i).index
  let row (i : Nat) := (entries q).get (id i)
  have uses (i : Nat) (h : i<last) : Uses (edges q C) (points i) (id i) (points (i+1)) := by
    obtain ⟨src,dst,_⟩ := steps i h
    refine ⟨(edges q C).get (id i),rfl,rfl,.inl ⟨?_,?_⟩⟩ <;>
      rw [show (edges q C).get (id i) = _ from Vector.getElem_map _ (id i).isLt]
    · exact congrArg Address.index src
    · exact congrArg Address.index dst
  apply LocalWords.emit_segments _ _ _ uses
  intro start len within radials
  let pos (i : Nat) := (v (start+i)).site
  let w (i : Nat) := length G (row (start+i))
  let c (i : Nat) := support G 0 (P).guard (row (start+i))
  have chunk (i : Nat) (inside : i<len) :
      RadialWidePeak.Step G (radial N) (detours q) dist (pos i) (pos (i+1)) (w i) (c i) := by
    obtain ⟨src,dst,selected⟩ := steps (start+i) (by omega)
    have yes := radials (start+i) (by omega) (by omega)
    have cheap : classify q (row (start+i)) = .radial := by simpa [macroRow,row] using yes
    have step := radial_step q dist 0 _ selected cheap
    rw [src,dst] at step
    exact step
  have shape := NativeRadialCompiler.no_peak q dist metric pos w c chunk
  let shifted (i : Nat) := points (start+i)
  let ids (i : Nat) := id (start+i)
  have wide : MultiGrid.NoPeak ((mesh q C).radius ∘ shifted) (mesh q C).factor len := by
    intro i j u ij ju ur
    change (NativeRoundedWide.W q (physicalSite (v (start+j)).index):ℝ) ≤
      2^exponent N * max (NativeRoundedWide.W q (physicalSite (v (start+i)).index):ℝ)
        (NativeRoundedWide.W q (physicalSite (v (start+u)).index):ℝ)
    simp only [physical_site]
    let F := (2+(radial N).eta)*NativeRadialAttenuation.pathFactor (parameters N).half (radial N)+1
    have coefficient : 0≤200*(distortion N:ℝ)*(F:ℝ) := by positivity
    have peak := NativeRoundedWide.no_peak q pos _ coefficient shape i j u ij ju ur
    have pay : 2*(200*(distortion N:ℝ)*(F:ℝ))≤2^exponent N :=
      (by ring : 2*(200*(distortion N:ℝ)*(F:ℝ))=400*(distortion N:ℝ)*(F:ℝ)).le.trans (rounded_factor_bound N)
    exact peak.trans (mul_le_mul_of_nonneg_right pay (by positivity))
  have seg (i : Nat) (bound : i<len) :
      Uses (edges q C) (shifted i) (ids i) (shifted (i+1)) ∧ macroRow q (ids i)=false :=
    ⟨uses (start+i) (by omega),radials (start+i) (by omega) (by omega)⟩
  obtain ⟨z,finish,live,path⟩ := LocalWords.radial_lift (g := mesh q C) (mac := macroRow q)
    (mesh_names q C) shifted ids len seg wide
  refine ⟨z,by simpa [shifted,points] using finish,live,?_⟩
  simpa [shifted,points,ids,LocalWords.slice_shift] using path

end UndirectedSSSP.NativeWideRows
