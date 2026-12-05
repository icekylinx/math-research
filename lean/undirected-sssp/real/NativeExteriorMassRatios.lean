import NativeGatePlateauMultiplicity

/-! Charge exterior DFS mass to original certificate edges. In each
parity class of positive integer gate slots, the raw price doubles
between successive enclosing groups. One edge pays at most four units
per parity class, including the shoulders inside zero pockets. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeExteriorMassRatios
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
variable {n : Nat} {I : Type*}
abbrev T (n : Nat) (I : Type*) := Tree n I Nat
abbrev E (n : Nat) (I : Type*) := Link n I Nat

def mass (fee : E n I→ℝ) (t : T n I) := (t.links.map fee).sum
abbrev live (k : Nat) (p : Option Nat) (h : Nat) := 0<h ∧ p≠some h ∧ h%2=k

def bill (fee : E n I→ℝ) (price : Nat→ℝ) (k : Nat) : T n I→Option Nat→ℝ
  | .leaf _,_ => 0
  | .join l e r,p =>
    (if live k p e.height then mass fee (l.join e r)/price e.height else 0)+
      bill fee price k l (some e.height)+bill fee price k r (some e.height)

private def meters (price : Nat→ℝ) (xs : List Nat) := (xs.map (fun a => 1/price a)).sum

private theorem decay (price : Nat→ℝ) {top : Nat} (positive : ∀h,0<h→h≤top→0<price h)
    (growth : ∀a b,0<a→a+2≤b→b≤top→2*price a≤price b)
    (a : Nat) (xs : List Nat) (ordered : (a::xs).Pairwise (fun x y => x+2≤y))
    (valid : ∀h∈a::xs,0<h ∧ h≤top) : meters price (a::xs)≤2/price a := by
  induction xs generalizing a with
  | nil =>
    have pos := positive a (valid _ List.mem_cons_self).1 (valid _ List.mem_cons_self).2
    simp only [meters,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact div_le_div_of_nonneg_right (by norm_num) pos.le
  | cons b bs ih =>
    have cut := (List.pairwise_cons.mp ordered).1 b List.mem_cons_self
    have later := fun h hh => valid h (List.mem_cons_of_mem a hh)
    have cp := positive a (valid _ List.mem_cons_self).1 (valid _ List.mem_cons_self).2
    have dp := positive b (later _ List.mem_cons_self).1 (later _ List.mem_cons_self).2
    have twice := growth a b (valid _ List.mem_cons_self).1 cut (later _ List.mem_cons_self).2
    have below : 2/price b≤1/price a := (div_le_div_iff₀ dp cp).mpr (by linarith)
    have rest := ih b (List.pairwise_cons.mp ordered).2 later
    change 1/price a+meters price (b::bs)≤_
    calc 1/price a+meters price (b::bs) ≤ 1/price a+1/price a := add_le_add le_rfl (rest.trans below)
         _ = 2/price a := by ring

private theorem total (fee : E n I→ℝ) (price : Nat→ℝ) (k top : Nat)
    (positive : ∀h,0<h→h≤top→0<price h) (growth : ∀a b,0<a→a+2≤b→b≤top→2*price a≤price b)
    (t : T n I) (order : t.Ordered) (bounded : ∀e∈t.links,e.height≤top)
    (funds : ∀u : Node t,∀(l r : T n I) (e : E n I),u.tree=l.join e r→0<e.height→∀z∈u.tree.links,fee z≤2*price e.height)
    (nonneg : ∀e∈t.links,0≤fee e)
    (p : Option Nat) (xs : List Nat) (old : ∀a∈xs,∃b,p=some b ∧ b≤a)
    (high : ∀b,p=some b→∀z∈t.links,z.height≤b)
    (chain : xs.Pairwise (fun x y => x+2≤y))
    (slots : ∀a∈xs,0<a ∧ a≤top ∧ a%2=k) (pay : ∀a∈xs,∀z∈t.links,fee z≤2*price a) :
    bill fee price k t p+mass fee t*meters price xs≤4*(t.links.length:ℝ) := by
  induction t generalizing p xs with
  | leaf => simp [bill,mass,Tree.links]
  | join l e r il ir =>
    let h := e.height
    let whole := l.join e r
    let buy := live k p h
    let ys := if buy then h::xs else xs
    have here : e∈whole.links := List.mem_cons_self
    have newHigh (z) (inside : z∈whole.links) : z.height≤h := by
      rcases List.mem_cons.mp inside with rfl|sub
      · rfl
      · exact order.2.2 z sub
    have older (a : Nat) (ha : a∈xs) : h≤a := by
      obtain ⟨b,where_,inc⟩ := old a ha
      exact (high b where_ _ here).trans inc
    have next : ys.Pairwise (fun x y => x+2≤y) := by
      by_cases ok : buy
      · rw [show ys=h::xs from ite_eq_left ok]
        refine List.pairwise_cons.mpr ⟨?_,chain⟩
        intro a atA
        obtain ⟨b,pb,ab⟩ := old a atA
        have less : h<b := lt_of_le_of_ne (high b pb _ here) (fun same => ok.2.1 (pb.trans (congrArg some same.symm)))
        have parity := (slots a atA).2.2
        have current := ok.2.2
        omega
      · simpa [ys,ok] using chain
    have kept : ∀a∈ys,0<a ∧ a≤top ∧ a%2=k := by
      by_cases ok : buy
      · intro a atA
        rcases List.mem_cons.mp (show a∈h::xs by simpa only [ys,ite_eq_left ok] using atA) with rfl|atA
        · exact ⟨ok.1,bounded e here,ok.2.2⟩
        · exact slots _ atA
      · simpa [ys,ok] using slots
    have supported : ∀a∈ys,∀z∈whole.links,fee z≤2*price a := by
      by_cases ok : buy
      · intro a atA
        rcases List.mem_cons.mp (show a∈h::xs by simpa only [ys,ite_eq_left ok] using atA) with rfl|atA
        · exact funds .root l r e rfl ok.1
        · exact pay _ atA
      · simpa [ys,ok] using pay
    have past : ∀a∈ys,∃b,some h=some b ∧ b≤a := by
      intro a atA
      refine ⟨h,rfl,?_⟩
      by_cases ok : buy
      · rcases List.mem_cons.mp (show a∈h::xs by simpa only [ys,ite_eq_left ok] using atA) with rfl|sub
        · rfl
        · exact older a sub
      · exact older a (by simpa only [ys,ite_eq_right ok] using atA)
    have charged : fee e*meters price ys≤4 := by
      cases view : ys with
      | nil => simp [meters]
      | cons a rest =>
        rw [view] at next kept supported
        have d := decay price positive growth a rest next (fun x hx => ⟨(kept _ hx).1,(kept _ hx).2.1⟩)
        have accept := supported _ List.mem_cons_self e here
        have pos := positive a (kept _ List.mem_cons_self).1 (kept _ List.mem_cons_self).2.1
        apply (mul_le_mul_of_nonneg_left d (nonneg e here)).trans
        rw [←mul_div_assoc,div_le_iff₀ pos]
        linarith only [accept]
    have left (z : E n I) (mem : z∈l.links) : z∈whole.links := List.mem_cons_of_mem _ (List.mem_append_left _ mem)
    have right (z : E n I) (mem : z∈r.links) : z∈whole.links := List.mem_cons_of_mem _ (List.mem_append_right _ mem)
    have lb := il order.1 (fun z hz => bounded z (left _ hz)) (fun v => funds (.left v))
      (fun z hz => nonneg z (left z hz)) (some h) ys past
      (fun b read z hz => (newHigh z (left z hz)).trans_eq (Option.some.inj read)) next kept
      (fun a ha z hz => supported a ha z (left z hz))
    have rb := ir order.2.1 (fun z hz => bounded z (right _ hz)) (fun v => funds (.right v))
      (fun z hz => nonneg z (right z hz)) (some h) ys past
      (fun b read z hz => (newHigh z (right z hz)).trans_eq (Option.some.inj read)) next kept
      (fun a ha z hz => supported a ha z (right z hz))
    have added : (if buy then mass fee whole/price h else 0)+mass fee whole*meters price xs=mass fee whole*meters price ys := by
      by_cases yes : buy
      · simp only [ys,ite_eq_left yes,meters,List.map_cons,List.sum_cons]
        ring
      · simp [ys,yes]
    have weight : mass fee whole=fee e+mass fee l+mass fee r := by
      simp [whole,mass,Tree.links,add_assoc]
    change (if buy then mass fee whole/price h else 0)+_+_+mass fee whole*meters price xs≤_
    simp only [Tree.links,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    rw [weight] at added ⊢
    nlinarith only [lb,rb,charged,added]

theorem bound (fee : E n I→ℝ) (price : Nat→ℝ) (top : Nat)
    (positive : ∀h,0<h→h≤top→0<price h) (growth : ∀a b,0<a→a+2≤b→b≤top→2*price a≤price b)
    (t : T n I) (order : t.Ordered) (bounded : ∀e∈t.links,e.height≤top)
    (funds : ∀u : Node t,∀(l r : T n I) (e : E n I),u.tree=l.join e r→0<e.height→∀z∈u.tree.links,fee z≤2*price e.height)
    (nonneg : ∀e∈t.links,0≤fee e) (k : Nat) : bill fee price k t none≤4*(t.links.length:ℝ) := by
  simpa [meters] using total fee price k top positive growth t order bounded funds nonneg none [] (by simp) (by simp) (by simp) (by simp) (by simp)

end UndirectedSSSP.NativeExteriorMassRatios
