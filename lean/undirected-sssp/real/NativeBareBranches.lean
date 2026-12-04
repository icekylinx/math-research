import NativeBareMetrics
import ReferencePivotBlocks

/-! Delete the root of the fine bare tree. Every remaining tree edge can
be expanded inside one actual pivot-deleted component of the original
reference MST. Fine marks are kept as distinct original sites. -/
noncomputable section
namespace UndirectedSSSP.NativeBareBranches

open scoped NNReal
open ReferenceFineSelection (Site AuxId armSlot)
open ReferenceFineForest (treeRows marked choose ArmIndex)
open ReferenceFineRefinement (priceAt priceAt_trail)
open ReferenceFineMetrics (Trail)
open ReferenceRadialAuxiliary (project)
open ReferenceDetours (Host)
open OriginalOutput (Incident)
open Bottleneck (Path)
open LocalArms (Uses)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "E" => treeRows out
local notation "reset" => ReferenceCorridors.pivotBits out
local notation "src" => (F).host 0

def Together (x y : Site out) : Prop := x=y ∨ ∃a b : Host out,a.succ=x ∧ b.succ=y ∧
  reset a=false ∧ reset b=false ∧ Path (ReferencePivotBlocks.Step out) a b

private theorem flip {x y : Host out} (st : ReferencePivotBlocks.Step out x y) : ReferencePivotBlocks.Step out y x := by
  obtain ⟨⟨i,dir⟩,keep,l,r,a,b⟩ := st
  exact ⟨(i,!dir),keep,by cases dir <;> exact r,by cases dir <;> exact l,b,a⟩

theorem Together.symm {x y} (w : Together out x y) : Together out y x := by
  rcases w with e|⟨a,b,s,t,p,q,path⟩
  · exact .inl e.symm
  · exact .inr ⟨b,a,t,s,q,p,Kruskal.reverse_path (flip out) path⟩

theorem Together.trans {x y z} (one : Together out x y) (two : Together out y z) : Together out x z := by
  rcases one with rfl|⟨a,b,s,t,p,q,path⟩
  · exact two
  rcases two with rfl|⟨c,d,u,v,f,h,r⟩
  · exact .inr ⟨a,b,s,t,p,q,path⟩
  obtain rfl := Fin.succ_injective _ (t.trans u.symm)
  exact .inr ⟨a,d,s,v,p,h,path.append r⟩

private theorem projected {u : Host out} (away : project out u≠0) : reset u=false ∧ project out u=u.succ := by
  cases h : reset u with
  | false => exact ⟨rfl,by simp [project,h]⟩
  | true => simp [project,h] at away

private theorem ordinary {x y : Site out} {j : ArmIndex out} (e : Incident (OriginalSSSP.Graph (E)) j x ((E).get j).weight y)
    (nx : x≠0) (ny : y≠0) : Together out x y := by
  let i := (ReferenceOwners.uncut out).get j
  let row := (HostReferencePairs.reduce out.reference.edges).get i
  have used : i∈ReferenceMarkedForest.unionIds out.first out.connected :=
    ReferenceOwnerRadii.named_in_selected out.tree.valid ((ReferenceOwners.uncut_iff out i).mp (List.get_mem _ j)).1
  obtain ⟨real,r,_,dirs⟩ := e
  obtain rfl := Option.some.inj r
  rw [ReferenceFinePhysical.literal] at dirs
  have way : ((project out row.left=x ∧ project out row.right=y) ∨ (project out row.left=y ∧ project out row.right=x)) := dirs
  rcases way with ⟨l,r⟩ | ⟨l,r⟩
  · obtain ⟨lf,lname⟩ := projected out (l ▸ nx)
    obtain ⟨rf,rname⟩ := projected out (r ▸ ny)
    exact .inr ⟨row.left,row.right,lname.symm.trans l,rname.symm.trans r,lf,rf,.cons ⟨(i,false),used,rfl,rfl,lf,rf⟩ (.nil _)⟩
  · obtain ⟨lf,lname⟩ := projected out (l ▸ ny)
    obtain ⟨rf,rname⟩ := projected out (r ▸ nx)
    exact .inr ⟨row.right,row.left,rname.symm.trans r,lname.symm.trans l,rf,lf,.cons ⟨(i,true),used,rfl,rfl,rf,lf⟩ (.nil _)⟩

private theorem inside {t vs ds} (trail : Trail (E) (choose out eta positive limit nonzero).kept
    (marked out eta positive limit nonzero) t vs ds) (nonroot : t.item.host≠0) : Together out t.item.host t.item.record.site := by
  induction trail with
  | root => exact .inl rfl
  | @step old prev edges x j earlier link kept clear ih =>
    have nprev : old.item.record.site≠0 := by
      intro bad
      obtain ⟨rest,head⟩ := earlier.head
      apply nonroot
      exact (earlier.in_owner (x:=0) (head ▸ bad ▸ List.mem_cons_self) (ReferenceFineForest.source_marked out eta positive limit nonzero)).symm
    have nnext : x≠0 := fun bad => Bool.noConfusion (clear.symm.trans (bad ▸ ReferenceFineForest.source_marked out eta positive limit nonzero))
    exact (ih nonroot).trans out (ordinary out link nprev nnext)

theorem mark_eq (x : Site out) : (F).mark ((F).host x)=(priceAt out eta positive limit nonzero x).item.host :=
  ReferenceMarkedForest.number_rep _ _

theorem mark_injective : Function.Injective (F).mark := (ReferenceFinePhysical.index out eta positive limit nonzero).unique

theorem nonzero_mark {x : Fin Q} (away : x≠src) : (F).mark x≠0 :=
  fun eq => away (mark_injective out eta positive limit nonzero (eq.trans (F).source_mark.symm))

private theorem arm (x : Site out) (notRoot : (F).host x≠src) : Together out ((F).mark ((F).host x)) x := by
  obtain ⟨atX,vs,ds,t,_⟩ := priceAt_trail out eta positive limit nonzero x
  have away := nonzero_mark out eta positive limit nonzero notRoot
  rw [mark_eq] at away ⊢
  have h := inside out eta positive limit nonzero t away
  rw [atX] at h
  exact h

def Edge (x y : Fin Q) : Prop :=
  x≠src ∧ y≠src ∧ ∃i∈NativeBareCorridors.handles out eta positive limit nonzero,Uses (F).bare x i y

theorem deleted {x y} (e : Edge out eta positive limit nonzero x y) : Together out ((F).mark x) ((F).mark y) := by
  obtain ⟨nx,ny,i,keep,rr,read,_,ends⟩ := e
  obtain rfl := Option.some.inj read
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp keep
  rw [NativeBareCorridors.bare_get,ReferenceFineForest.tree_read] at ends
  let a := ((E).get j).left
  let b := ((E).get j).right
  have forward (ha : (F).host a≠src) (hb : (F).host b≠src) : Together out ((F).mark ((F).host a)) ((F).mark ((F).host b)) := by
    have lo : a≠0 := fun eq => ha (congrArg (F).host eq)
    have hi : b≠0 := fun eq => hb (congrArg (F).host eq)
    have inside : Together out a b := ordinary out (j:=j) ⟨(E).get j,rfl,rfl,.inl ⟨rfl,rfl⟩⟩ lo hi
    exact ((arm out eta positive limit nonzero a ha).trans out inside).trans out ((arm out eta positive limit nonzero b hb).symm out)
  rcases ends with ⟨u,v⟩|⟨u,v⟩
  · change (F).host a=x at u
    change (F).host b=y at v
    subst x; subst y
    exact forward nx ny
  · change (F).host a=y at u
    change (F).host b=x at v
    subst y; subst x
    exact (forward ny nx).symm out

theorem connected {x y} (path : Path (Edge out eta positive limit nonzero) x y) : Together out ((F).mark x) ((F).mark y) := by
  induction path with
  | nil => exact .inl rfl
  | cons e _ ih => exact (deleted out eta positive limit nonzero e).trans out ih

end UndirectedSSSP.NativeBareBranches
