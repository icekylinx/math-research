import NativeGraftPositiveScale
import NativeCertificateRestrictions
import NativeScaleDivergence

/-! Enumerate the owned clock clusters before placement. Each retained
row points into the full physical certificate, including contracted source
names, and uses the unit selected by the shared scale program. -/

noncomputable section
namespace UndirectedSSSP.NativePreplacementClocks
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Header Level Metric prepare assign select compute mass physicalMass)
open NativeCertificateRestrictions (Node)
open NativeGraftPositiveScale (Input Edge view)
open NativeScaleClocks (allowance owns)
variable {n : Nat}

def weight (t : Input n) : ℝ := (t.links.map (fun e => (e.id:ℝ))).sum

private theorem forkWeight (l r : Input n) (e : Edge n) :
    weight (.join l e r)=(e.id:ℝ)+(weight l+weight r) := by
  simp only [weight,Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append]

private theorem vanished (t : Input n) (free : ∀e∈t.links,(e.id:ℝ)=0) : weight t=0 := by
  induction t with
  | leaf => rfl
  | join l z r il ir =>
    rw [forkWeight,free _ List.mem_cons_self,
      il (fun e h => free e (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
      ir (fun e h => free e (List.mem_cons_of_mem _ (List.mem_append_right _ h)))]
    norm_num

theorem mass_bound (t : Input n) (ordered : t.Ordered)
    (free : ∀e∈t.links,e.height≤0 → (e.id:ℝ)=0) :
    weight t≤physicalMass (view t) := by
  induction t with
  | leaf => rfl
  | join l z r il ir =>
    by_cases pos : 0<z.height
    · have a := il ordered.1 (fun e h => free e (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      have b := ir ordered.2.1 (fun e h => free e (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      rw [forkWeight,view,dite_eq_left pos]
      simp only [physicalMass,Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append] at *
      linarith
    · have all (e : Edge n) (mem : e∈(l.join z r).links) : (e.id:ℝ)=0 := by
        apply free e mem
        rcases List.mem_cons.mp mem with rfl|below
        · exact le_of_not_gt pos
        · exact (ordered.2.2 _ below).trans (le_of_not_gt pos)
      rw [vanished _ all,view,dite_eq_right pos]
      rfl

structure Host (t : Input n) where
  source : Node t
  level : Level

/-- The original and calibrated trees are traversed together. A collapsed
zero component produces a calibrated leaf; equal-unit descendants retain
their children but issue no separate host. -/
def scan {t : Input n} : (u : Input n)→(Node u→Node t)→Tree n (Edge n) Level→
    Option Header→List (Host t)→List (Host t)
  | .join l _ r,loc,.join L z R,p,tail =>
    let rest := scan l (loc ∘ Node.left) L (some z.height.now)
      (scan r (loc ∘ Node.right) R (some z.height.now) tail)
    if owns p z.height then ⟨loc .root,z.height⟩::rest else rest
  | _,_,_,_,tail => tail

def hosts (C : Nat) (pos : 0<C) (t : Input n) : List (Host t) :=
  scan t id (NativeScaleMass.native C pos (view t)) none []

def ratio {t : Input n} (h : Host t) := weight h.source.tree/h.level.now.tape.unit

private theorem accounted {t : Input n} (C : Nat) (cp : 0<C) (u : Input n)
    (ordered : u.Ordered) (free : ∀e∈u.links,e.height≤0 → (e.id:ℝ)=0)
    (loc : Node u→Node t) (exact_ : ∀v,(loc v).tree=v.tree)
    (p : Option Header) (tail : List (Host t))
    (valid : NativeScaleMass.Safe C p (assign p (prepare C cp (view u)))) :
    ((scan u loc (assign p (prepare C cp (view u))) p tail).map ratio).sum≤
      allowance p (assign p (prepare C cp (view u)))+(tail.map ratio).sum := by
  induction u generalizing p tail with
  | leaf => simp [scan,view,prepare,assign,allowance]
  | join l e r il ir =>
    by_cases live : 0<e.height
    · let shape : Metric := ⟨e.height,live,e.id⟩
      let L := prepare C cp (view l)
      let R := prepare C cp (view r)
      let d := compute C cp shape L R
      let v := select d p
      let left := assign (some v.now) L
      let right := assign (some v.now) R
      let z : Link n (Edge n) Level := ⟨e.tail,e.head,e,v⟩
      have computed : assign p (prepare C cp (view (l.join e r)))=.join left z right := by
        rw [view,dite_eq_left live]
        rfl
      rw [computed] at valid ⊢
      obtain ⟨good,_,_,_,_,vl,vr⟩ := valid
      let rest := scan r (loc ∘ Node.right) right (some v.now) tail
      have boundR := ir ordered.2.1
        (fun e h => free e (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
        (loc ∘ Node.right) (fun x => exact_ (.right x)) (some v.now) tail vr
      have boundL := il ordered.1
        (fun e h => free e (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        (loc ∘ Node.left) (fun x => exact_ (.left x)) (some v.now) rest vl
      change (rest.map ratio).sum≤allowance (some v.now) right+(tail.map ratio).sum at boundR
      let both := scan l (loc ∘ Node.left) left (some v.now) rest
      change (both.map ratio).sum≤allowance (some v.now) left+(rest.map ratio).sum at boundL
      have physical := mass_bound (l.join e r) ordered free
      have eqMass : v.node.span=(C:ℝ)*physicalMass (view (l.join e r)) := by
        rw [show v.node=d from NativeScaleDivergence.node_selected d p]
        rw [←NativeScaleRoots.actual_mass C cp,view,dite_eq_left live]
        rfl
      have nonneg : 0≤weight (l.join e r) := List.sum_nonneg (by
        intro x h
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact a.id.coe_nonneg)
      have fit : weight (l.join e r)≤v.node.span := by
        rw [eqMass]
        exact physical.trans (le_mul_of_one_le_left (nonneg.trans physical) (by exact_mod_cast cp))
      have width : 0<v.now.tape.unit := good.positive.trans_le (good.ladder.at_least good.positive)
      let host : Host t := ⟨loc .root,v⟩
      have per : ratio host≤v.node.span/v.now.tape.unit := by
        change weight (loc .root).tree/v.now.tape.unit≤_
        rw [exact_]
        exact div_le_div_of_nonneg_right fit width.le
      change ((if owns p v then host::both else both).map ratio).sum≤
        ((if owns p v then 3+v.node.span/v.now.tape.unit else 0)+allowance (some v.now) left+
        allowance (some v.now) right)+(tail.map ratio).sum
      cases owns p v <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons] <;>
        linarith only [boundR,boundL,per]
    · rw [view,dite_eq_right live]
      simp only [prepare,assign,scan,allowance,zero_add,le_refl]

theorem budget (C : Nat) (cp : 0<C) (t : Input n) (ordered : t.Ordered)
    (free : ∀e∈t.links,e.height≤0 → (e.id:ℝ)=0) :
    ((hosts C cp t).map ratio).sum≤allowance none (NativeScaleMass.native C cp (view t)) := by
  have valid := NativeScaleMass.safe C cp (view t) (NativeGraftPositiveScale.ordered t ordered)
  simpa only [hosts,
    NativeScaleMass.native,List.map_nil,List.sum_nil,add_zero] using
    accounted C cp t ordered free id (fun _ => rfl) none [] valid

private theorem widths {t : Input n} (C : Nat) (u : Input n) (loc : Node u→Node t)
    (tree : Tree n (Edge n) Level) (p : Option Header) (valid : NativeScaleMass.Safe C p tree)
    (tail : List (Host t)) (past : ∀h∈tail,0<h.level.now.tape.unit) :
    ∀h∈scan u loc tree p tail,0<h.level.now.tape.unit := by
  induction u generalizing p tree tail with
  | leaf => exact past
  | join l e r il ir =>
    cases tree with
    | leaf => exact past
    | join L z R =>
      obtain ⟨good,_,_,_,_,left,right⟩ := valid
      have below := il (loc ∘ Node.left) L (some z.height.now) left _
        (ir (loc ∘ Node.right) R (some z.height.now) right tail past)
      rw [scan]
      split
      · intro h member
        rcases List.mem_cons.mp member with rfl|stored
        · exact good.positive.trans_le (good.ladder.at_least good.positive)
        · exact below h stored
      · exact below

theorem positive (C : Nat) (cp : 0<C) (t : Input n) (ordered : t.Ordered) :
    ∀h∈hosts C cp t,0<h.level.now.tape.unit :=
  widths C t id _ none (NativeScaleMass.safe C cp _ (NativeGraftPositiveScale.ordered _ ordered)) [] (by simp)

end UndirectedSSSP.NativePreplacementClocks
