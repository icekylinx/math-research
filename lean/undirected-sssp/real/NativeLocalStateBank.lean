import NativeLocalFastStage
import NativeShellDiscovery

/-! A complete ordinary state and arc constructor for the numbered local
input. Its mesh reads only dense arrays. The numerical near test is frozen
once per input row and shared by both directions and all four tail states. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalStateBank

open scoped NNReal BigOperators
open NativeNearComponents NativeNearTables
open NativeShellDiscovery (roots levels root_read level_read)
open LocalCopies (Mesh Copy Arc native legal near)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open LocalArms (Uses)
variable {n m : Nat} (q : Input n m) (positive : 0<q.exponent)

def mesh : Mesh n :=
  let components := (parts q).2.owner
  let mins := roots q
  let slots := levels q
  let radius := q.radius
  { radius := fun x => radius.get x
    factor := (twice q.exponent 1:ℝ≥0)
    component := fun x => mins.get (components.get x)
    bottom := fun x => positiveBase (radius.get x)
    level := slots.get
    nonnegative := fun x => (radius.get x).property
    one := by
      have le : 1≤twice q.exponent 1 := by simpa [twice_eq] using (factor q positive).le
      exact_mod_cast le
    basePositive := fun x => by
      have pos : 0<positiveBase (r q x) := by unfold positiveBase; split <;> positivity
      exact_mod_cast pos
    lower := fun x pos => by
      change ((positiveBase (r q ((roots q).get (block q x)))):ℝ)*((twice q.exponent 1:ℝ≥0):ℝ)^((levels q).get x)≤_
      rw [root_read,level_read q positive,twice_eq,mul_one]
      have h := NNReal.coe_le_coe.mpr (brackets q positive x (by exact_mod_cast pos)).1
      simpa only [base,NNReal.coe_mul,NNReal.coe_pow] using h
    upper := fun x pos => by
      change _<((positiveBase (r q ((roots q).get (block q x)))):ℝ)*((twice q.exponent 1:ℝ≥0):ℝ)^((levels q).get x+1)
      rw [root_read,level_read q positive,twice_eq,mul_one]
      have h := NNReal.coe_lt_coe.mpr (brackets q positive x (by exact_mod_cast pos)).2
      simpa only [base,NNReal.coe_mul,NNReal.coe_pow] using h }

theorem scale : (mesh q positive).factor=(2:ℝ)^q.exponent := by
  change ((twice q.exponent 1:ℝ≥0):ℝ)=_
  rw [twice_eq,mul_one]; norm_cast

private theorem price_test (x y : Fin n) :
    (mesh q positive).radius x≤(mesh q positive).factor^2*(mesh q positive).radius y ↔ r q x≤k q^2*r q y := by
  change (r q x:ℝ)≤((twice q.exponent 1:ℝ≥0):ℝ)^2*(r q y:ℝ) ↔ _
  rw [twice_eq,mul_one,←NNReal.coe_pow,←NNReal.coe_mul,NNReal.coe_le_coe]

theorem names : LocalPlacement.NamesNear q.es (mesh q positive) q.macros.get := by
  intro x y i inc rad px py a b
  have close : NativeGrid.joined (r q) (k q) x y := by
    exact ⟨by exact_mod_cast px,by exact_mod_cast py,(price_test q positive _ _).mp a,(price_test q positive _ _).mp b⟩
  have eq := adjacent q ((directed q x y).mpr ⟨i,inc,rad,close⟩)
  exact congrArg (roots q).get eq

def flags := MSTTreeBuilder.flagIds m (ids q)

theorem flagged (i : Fin m) {x y} (inc : Uses q.es x i y) (rad : q.macros.get i=false) :
    (flags q).get i=true ↔ near (mesh q positive) x y := by
  have flip (a b) (c : NativeGrid.joined (r q) (k q) a b) : NativeGrid.joined (r q) (k q) b a :=
    ⟨c.2.1,c.1,c.2.2.2,c.2.2.1⟩
  have aligned : NativeGrid.joined (r q) (k q) (q.es.get i).left (q.es.get i).right ↔ NativeGrid.joined (r q) (k q) x y := by
    obtain ⟨e,read,_,ways⟩ := inc
    obtain rfl := Option.some.inj read
    rcases ways with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
    · rw [a,b]; exact ⟨flip _ _,flip _ _⟩
  rw [show (flags q).get i=true ↔ _ from MSTTreeBuilder.flagged _ _,selected,and_iff_right rad,aligned]
  constructor
  · intro close
    have cc := adjacent q ((directed q x y).mpr ⟨i,inc,rad,close⟩)
    unfold LocalCopies.near
    exact ⟨by exact_mod_cast close.1,by exact_mod_cast close.2.1,congrArg (roots q).get cc,
      (price_test q positive _ _).mpr close.2.2.1,(price_test q positive _ _).mpr close.2.2.2⟩
  · rintro ⟨a,b,_,l,r⟩
    exact ⟨by exact_mod_cast a,by exact_mod_cast b,(price_test q positive _ _).mp l,(price_test q positive _ _).mp r⟩

def next (g : Mesh n) (mac close : Bool) (c : Copy n) (y : Fin n) : Option (Copy n) :=
  if legal g c then
    if mac then some (native y .inward) else
      let u := if close then LocalCopies.merge c.phase (LocalCopies.memory g c) (g.level y) else g.level y
      let forward := close || match c.phase with
        | .inward => decide (g.radius y≤g.radius c.site)
        | .outward => decide (g.radius c.site≤g.radius y)
      if forward ∧ LocalCopies.fits g c.phase y u then some (LocalCopies.address g c.phase y u) else none
  else none

theorem next_exact (g : Mesh n) (mac close : Bool) (c : Copy n) (y : Fin n)
    (same : mac=false → (close=true ↔ near g c.site y)) : next g mac close c y=LocalCopies.advance g mac c y := by
  cases mac with
  | true => simp only [next,LocalCopies.advance,ite_true]
  | false =>
    have criterion := same rfl
    cases flag : close <;> obtain ⟨x,phase,adj⟩ := c <;> cases phase <;>
      simp_all [next,LocalCopies.advance,LocalCopies.direction,LocalCopies.nextMemory]

def scatter (g : Mesh n) (mac close : Bool) (i : Fin m) (x y : Fin n) : List (Arc n m) :=
  (LocalCopies.copies x).filterMap (fun c => (next g mac close c y).map (fun d => ⟨c,some i,d⟩))

def bank :=
  let g := mesh q positive
  let mask := flags q
  let rows := (List.finRange m).flatMap (fun i =>
    let e := q.es.get i
    let mac := q.macros.get i
    let close := mask.get i
    scatter g mac close i e.left e.right ++ scatter g mac close i e.right e.left)
  rows ++ LocalCopies.switches g

theorem bank_exact : bank q positive=NativeWideBlocks.bank q.es (mesh q positive) q.macros.get := by
  have part (i : Fin m) (x y : Fin n) (inc : Uses q.es x i y) :
      scatter (mesh q positive) (q.macros.get i) ((flags q).get i) i x y =
      LocalCopies.scatter (mesh q positive) q.macros.get i x y := by
    unfold scatter LocalCopies.scatter
    apply List.filterMap_congr
    intro c mem
    have eq := (LocalCopies.copies_mem x c).mp mem
    rw [next_exact _ _ _ _ _ (fun rad => eq.symm ▸ flagged q positive i inc rad)]
  simp only [bank,NativeWideBlocks.bank,LocalCopies.rows,List.append_cancel_right_eq]
  apply List.flatMap_congr
  intro i _
  rw [part i _ _ ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,part i _ _ ⟨_,rfl,rfl,.inr ⟨rfl,rfl⟩⟩]

theorem size : (bank q positive).length≤8*m+4*n := by
  rw [bank_exact,NativeWideBlocks.bank,List.length_append]
  exact Nat.add_le_add (LocalCopies.rows_size ..) (NativeWideBlocks.switches_size _)

def shellWork := NativeRadialSCC.traversalWork (links q) + (NativeShellDiscovery.trace q).pops +
  (NativeShellDiscovery.trace q).scans + (NativeShellDiscovery.trace q).comparisons +
  2*n*q.exponent + ∑ a : Block q, (2*((groups q).get a).length)*q.exponent

theorem shell_work : shellWork q≤8*m+10*n+4*n*q.exponent := by
  have a := graph_work q
  obtain ⟨b,c,d⟩ := NativeShellDiscovery.work q
  unfold shellWork
  rw [additions]
  have eq : 2*n*q.exponent+2*n*q.exponent=4*n*q.exponent := by ring
  omega

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

def input : Input n m :=
  let p := NativeLocalFastStage.physical es conn s
  ⟨es,p.radius,p.macros,NativeLocalFastStage.exponent n⟩

def build := bank (input es conn s) (Nat.succ_pos _)

theorem original {N : Nat} (w : OriginalLocal.Word es N)
    (optimal : ∀a,PathBound.Weighted (LocalArms.physical es) (w.sites 0) (w.sites (Fin.last N)) a → OriginalLocal.cost w≤a) :
    let q := input es conn s
    let g := mesh q (Nat.succ_pos _)
    ∃c,c.site=w.sites (Fin.last N) ∧ legal g c ∧ LocalWords.Lift es g q.macros.get
      (native (w.sites 0) .inward) c (List.ofFn w.ids) := by
  let q := input es conn s
  apply NativeLocalFastStage.entrance es conn s (mesh q (Nat.succ_pos _)) (names q _) rfl (scale q _) w optimal

theorem original_size : (build es conn s).length≤8*m+4*n := size _ _

theorem original_shell_work : shellWork (input es conn s)≤8*m+10*n+4*n*(3+4*Accounting.bits (Accounting.bits (n+2))) := by
  apply (shell_work _).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (NativeLocalFastStage.exponent_le n)) _

end UndirectedSSSP.NativeLocalStateBank
