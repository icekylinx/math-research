import NativeRetimePayment
import NativeRetimeNormalBuild

/-! The twice-radius reserve of a concrete callback cluster fits
the scale node's physical span. Real temporary scale breaks therefore
satisfy the calendar's alternative for its posted reserve. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimeScaleSafety
open scoped NNReal
open NativeScaleRoots (Metric Node Header Level root mass compute prepare assign select)
open NativePhysicalRetime (T original metricMass flag)
open NativeScaleClocks (clocks)
open NativeClockBlueprint (size)
open NativeCappedForest (ClockTree)
open NativeRetimeNormalBuild (Ratio Good)
open NativeColdGeometry (View)
open MarkTree (Site)

def Static (reserve : Nat→ℝ) : Option ℝ→Nat→ClockTree→Prop
  | _,_,.vertex _ => True
  | p,i,.join l w r => Ratio p w (reserve i) ∧
      Static reserve (some w) (i+1) l ∧ Static reserve (some w) (i+1+size l) r

def Fits (reserve : Nat→ℝ) : Nat→T→Prop
  | _,.leaf _ => True
  | i,.join l e r => reserve i≤2*metricMass (.join l e r) ∧
      Fits reserve (i+1) l ∧ Fits reserve (i+1+size (original l)) r

theorem fitsNode {t : T} (cp : 0<2) : 2*metricMass t≤mass (prepare 2 cp t) := by
  induction t with
  | leaf => simp [metricMass,prepare,mass,root]
  | join l e r il ir =>
    change 2*((e.height.length:ℝ)+metricMass l+metricMass r)≤
      (2:ℝ)*(e.height.height+e.height.length)+mass (prepare 2 cp l)+mass (prepare 2 cp r)
    linarith only [il,ir,e.height.positive]

theorem size_eq (C : Nat) (cp : 0<C) (p : Option Header) (t : T) :
    size ((clocks (assign p (prepare C cp t))).erase flag)=size (original t) := by
  induction t generalizing p with
  | leaf => rfl
  | join l e r il ir => simp only [prepare,assign,clocks,NativeMergeHierarchy.Tree.erase,original,size,il,ir]

theorem geom (reserve : Nat→ℝ) (i : Nat) (t : T) (p : Option Header)
    (safe : NativeScaleMass.Safe 2 p (assign p (prepare 2 (by decide) t))) (fits : Fits reserve i t) :
    Static reserve (p.map (fun h => h.tape.unit)) i ((clocks (assign p (prepare 2 (by decide) t))).erase flag) := by
  induction t generalizing i p with
  | leaf => trivial
  | join l e r il ir =>
    let C := compute 2 (by decide) e.height (prepare 2 (by decide) l) (prepare 2 (by decide) r)
    let v := select C p
    have node : v.node=C := NativeScaleDivergence.node_selected C p
    obtain ⟨_,_,_,rel,_,ls,rs⟩ := safe
    obtain ⟨cost,lc,rc⟩ := fits
    have bound : reserve i≤C.span := cost.trans (fitsNode (t:=l.join e r) (by decide))
    refine ⟨?_,il (i+1) (some v.now) ls lc,?_⟩
    · intro y seen
      cases p with
      | none => contradiction
      | some parent =>
        obtain rfl := Option.some.inj seen
        have normalized := (rel parent rfl).normalized
        change (∃m:Nat,parent.tape.unit=(m:ℝ)*v.now.tape.unit) ∨ 2*v.node.span<parent.tape.unit at normalized
        rw [node] at normalized
        exact normalized.imp_right (fun gap => by linarith only [bound,gap])
    · change Static reserve (some v.now.tape.unit) (i+1+size ((clocks (assign (some v.now) (prepare 2 (by decide) l))).erase flag)) _
      rw [size_eq]
      exact ir _ (some v.now) rs rc

theorem good (reserve : Nat→ℝ) (read : Nat→Option A) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t)
    (p : Option ℝ) (i j : Nat) (known : Static reserve p i t) :
    Good (NativeColdGeometry.build reserve read p i j t pos).view := by
  induction t generalizing p i j with
  | vertex b =>
    rw [NativeColdGeometry.build]
    cases found : read j <;> trivial
  | join l w r il ir =>
    let left := NativeColdGeometry.build reserve read (some w) (i+1) j l pos.2.1
    let right := NativeColdGeometry.build reserve read (some w) left.nextNode left.nextLeaf r pos.2.2
    have next : left.nextNode=i+1+size l := (NativeColdGeometry.measured ..).1
    have a : Good left.view := il pos.2.1 _ _ _ known.2.1
    have b : Good right.view := ir pos.2.2 _ _ _ (next.symm ▸ known.2.2)
    rw [NativeColdGeometry.build]
    change Good (NativeColdGeometry.node (p:=p) w pos.1 reserve i left.view right.view)
    unfold NativeColdGeometry.node
    split
    · trivial
    · split
      next same =>
        subst p
        exact ⟨a,b⟩
      next => exact ⟨known.1,a,b⟩

end UndirectedSSSP.NativeRetimeScaleSafety
