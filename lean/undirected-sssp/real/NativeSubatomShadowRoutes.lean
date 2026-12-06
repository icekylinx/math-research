import NativeSubatomShadowLinks

/-! Every finite gate and both endpoints of every corridor have a
continuous admitted shadow path all the way to their own recovered
pivot. The witness uses exactly the selected priced parent incidences. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomShadowRoutes
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLocalFastOwners (marked ids)
open NativeSubatomShadowParents (index)
open NativeSubatomShadowLinks (seeds inherited)
open ReferenceFineMetrics (Entry)
open ReferenceShadows (TreeLink Descends Demand)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
set_option quotPrecheck false
local notation "rows" => ReferenceFineMetrics.trace es (ids es conn s) (marked es conn s)
local notation "table" => index es conn s

private theorem provenance (adj : HardHosts.Rows n m) (k : Nat) (seen : Vector Bool n) (pending : List (Entry n m))
    (r : Entry n m) (used : r∈ReferenceFineMetrics.run es adj k seen pending) :
    r∈pending ∨ ∃p∈ReferenceFineMetrics.run es adj k seen pending,r∈ReferenceFineMetrics.children es adj p := by
  induction k generalizing seen pending with
  | zero => contradiction
  | succ k ih =>
    cases pending with
    | nil => contradiction
    | cons p ps =>
      cases bit : seen.get p.item.record.site <;> simp only [ReferenceFineMetrics.run,bit,Bool.false_eq_true,↓reduceIte] at used ⊢
      case true =>
        rcases ih _ _ used with before|parent
        · exact .inl (List.mem_cons_of_mem _ before)
        · exact .inr parent
      case false =>
        rcases List.mem_cons.mp used with rfl|rest
        · exact .inl List.mem_cons_self
        · rcases ih _ _ rest with queued|⟨q,found,fromQ⟩
          · rcases List.mem_append.mp queued with child|old
            · exact .inr ⟨p,List.mem_cons_self,child⟩
            · exact .inl (List.mem_cons_of_mem _ old)
          · exact .inr ⟨q,List.mem_cons_of_mem _ found,fromQ⟩

private theorem ancestor (r : Entry n m) (found : r∈rows) :
    Descends table r.item.record.site r.item.host := by
  rcases provenance es _ _ _ _ r found with seed|⟨p,present,child⟩
  · obtain ⟨t,xt,rfl⟩ := List.mem_map.mp seed
    obtain ⟨site,_,rfl⟩ := List.mem_map.mp xt
    exact .nil _
  · obtain ⟨⟨z,i⟩,_,eq⟩ := List.mem_map.mp child
    obtain rfl := eq
    have par := (NativeSubatomShadowParents.stored es conn s z p.item.record.site i).mpr
      ⟨_,found,rfl,rfl⟩
    exact .cons (((table).up_iff _ _).mpr ⟨i,par⟩) (ancestor p present)
termination_by r.item.record.depth
decreasing_by subst r;exact Nat.lt_succ_self _

theorem reaches (x : Fin n) : Descends table x (NativeLocalArmBounds.owner es conn s x) := by
  obtain ⟨r,hit⟩ := ReferenceFineMetrics.table_complete es _ _ (NativeLocalFastOwners.reaches es conn s) x
  obtain ⟨found,site,_⟩ := ReferenceFineMetrics.table_read hit
  have saved : (NativeLocalFastOwners.records es conn s).get x=r := by
    unfold NativeLocalFastOwners.records
    rw [show ((ReferenceFineMetrics.table es (ids es conn s) (marked es conn s)).map _).get x=_ from Vector.getElem_map _ x.isLt]
    rw [show (ReferenceFineMetrics.table es (ids es conn s) (marked es conn s))[x.val]=some r from hit]
    rfl
  rw [←NativeLocalFastOwners.owner,saved,←site]
  exact ancestor es conn s r found

variable (j : Nat) (allow : ℝ≥0→Prop)
def Step (x y : Fin n) := ∃e∈inherited es conn s j, allow (ofLex e.stamp).1 ∧ e.child=x ∧ e.parent=y

variable (down : ∀{a b},a≤b → allow b → allow a)
include down in
theorem ascent {d : Demand n} (member : d∈seeds es conn s j) (paid : allow d.price) :
    Path (Step es conn s j allow) d.anchor (NativeLocalArmBounds.owner es conn s d.anchor) := by
  have climb {u v : Fin n} (steps : Descends table u v) (start : Descends table d.anchor u) :
      Path (Step es conn s j allow) u v := by
    induction steps with
    | nil => exact .nil _
    | cons up _ ih =>
      obtain ⟨i,parent⟩ := ((table).up_iff _ _).mp up
      obtain ⟨p,kept,small⟩ := (NativeSubatomShadowLinks.admitted es conn s j parent allow down).mpr ⟨d,member,start,paid⟩
      exact .cons ⟨_,kept,small,rfl,rfl⟩ (ih (start.append (.cons up (.nil _))))
  exact climb (reaches es conn s _) (.nil _)

end UndirectedSSSP.NativeSubatomShadowRoutes
