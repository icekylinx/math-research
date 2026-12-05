import NativeMountedExteriorCoverage

/-! Partition the actual mounted port transitions at each positive exterior
header into within-child transitions and the issued last-to-first roads.
Price the latter with the chooser installed on the shared prefix clock. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMountedExteriorPayments
open scoped NNReal
open NativeMountedExteriorInstall (book group choices extremes crossings)
open NativeMountedExteriorCoverage (word)
open NativeAdjacentBoundaries (boundary)
variable {V : Type*}

def links (xs : List V) := xs.zip xs.tail

def ends (xs : List V) := xs.head?.bind (fun x => xs.getLast?.map fun y => (x,y))

private theorem front (ws : List (List V)) :
    ((ws.filterMap ends).head?.map Prod.fst)=ws.flatten.head? := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | nil => simpa [ends] using ih
    | cons x xs =>
      rw [List.flatten_cons,List.head?_append]
      have tail := List.getLast?_eq_some_getLast (l:=x::xs) (by simp)
      simp [ends,tail]

private theorem insert_crossings (first : V×V) (xs : List (V×V)) :
    crossings (first::xs)=(xs.head?.map (fun n => (first.2,n.1))).toList++crossings xs := by
  cases xs <;> rfl

theorem bridges (w : List V) (ws : List (List V)) :
    crossings ((w::ws).filterMap ends)=boundary w ws.flatten++crossings (ws.filterMap ends) := by
  cases w with
  | nil => simp [ends,boundary]
  | cons x xs =>
    have tail := List.getLast?_eq_some_getLast (l:=x::xs) (by simp)
    simp only [List.filterMap_cons,ends,List.head?_cons,Option.bind_some,tail,Option.map_some,
      insert_crossings,boundary]
    rw [←front ws]
    cases (ws.filterMap ends).head? <;> rfl

theorem partition (ws : List (List V)) :
    (links ws.flatten).Perm (ws.flatMap links++crossings (ws.filterMap ends)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons,links,NativeAdjacentBoundaries.append,List.flatMap_cons,bridges]
    change (links w++boundary w ws.flatten++links ws.flatten).Perm _
    rw [List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)

open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Forest)
open NativeWideDefining (Vertex)
open NativeGroupKeys (Member)
open NativeOrdinaryGraftedMetric (pick base)
open NativeClippedBoundaryTape (Row)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p idx ε}
local notation "rows" => NativeShadowMerge.records q limit
local notation "catalog" => NativeCatalogBoundaries.catalog (NativeShadowMerge.records q limit)
local notation "view" => NativeRosterDirectory.build (NativeShadowMerge.records q limit)
local notation "prior" => NativeShadowChildren.build q limit (view)
local notation "ix" => NativeShadowChildren.index q limit (view) (prior)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "P" => NativeOrdinaryGraftedMetric.points q
variable (f : Forest bank)
def ports (a : Member rows) := (word f a).map Prod.snd

private theorem project (w : List (NativeExteriorPortExtrema.Entry V)) :
    ends (w.map Prod.snd)=extremes w := by
  simp only [ends,extremes,List.head?_map,List.getLast?_map]
  cases w.head? <;> cases w.getLast? <;> rfl

def released (a : Member rows) := (group (book f) (view) a).map fun x => (x.src,x.dst)

theorem decomposition (a : Member rows) {l r : NativeRecordLegs.Outer q} {e}
    (raw : a.val.tree=l.join e r) (hp : e.height≠0)
    (valid : NativeMountedPortBlocks.Blocks (fun z : NativeExteriorPortExtrema.Entry (Vertex q) =>
      NativeShadowGroups.embed q z.2) (NativeIndexedGroups.rebuild (ix) a) (word f a)) :
    (links (ports f a)).Perm (((ix).children a e.height).flatMap (fun b => links (ports f b))++released f a) := by
  let kids := (ix).children a e.height
  obtain ⟨_,layout⟩ := NativeMountedExteriorCoverage.children f a raw hp valid
  have childWords : ports f a=(kids.map (ports f)).flatten := by
    rw [ports,layout,List.map_flatten]
    simp only [List.map_map,Function.comp_def]
    rfl
  have joins : released f a=crossings ((kids.map (ports f)).filterMap ends) := by
    rw [released,NativeMountedExteriorCoverage.receipts f a raw hp]
    simp only [List.filterMap_map]
    apply congrArg crossings
    apply List.filterMap_congr
    intro b _
    exact (project _).symm
  rw [joins,childWords]
  simpa only [List.flatMap_map,Function.comp_def] using partition (kids.map (ports f))

variable (eps : 0<ε)
local notation "paid" => pick (base q) (NativeOrdinaryBoundaryMetric.buckets (choices f eps))
local notation "wd" => NativeBufferedWidths.width idx ε

def money (xy : Vertex q×Vertex q) : ℝ := ((paid xy.1 xy.2).amount:ℝ)

def spending (a : Member rows) : ℝ :=
  match a.val.tree with
  | .leaf _ => 0
  | .join _ e _ => ((released f a).map (money f eps)).sum/(wd e.height/2)

theorem paid_le (a : Member rows) :
    spending f eps a≤NativeMountedExteriorBudget.invoice f (fun h _ => wd h/2) a := by
  cases read : a.val.tree with
  | leaf => simp [spending,NativeMountedExteriorBudget.invoice,read]
  | join l e r =>
    simp only [spending,NativeMountedExteriorBudget.invoice,read,released,List.map_map,
      Function.comp_def,NativeMountedExteriorInstall.charge]
    apply div_le_div_of_nonneg_right _ (by unfold NativeBufferedWidths.width;positivity)
    apply List.sum_le_sum
    intro offer chosen
    apply NNReal.coe_le_coe.mpr
    apply NativeMountedExteriorInstall.bought
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨a,List.mem_attach _ _,chosen⟩

theorem actual : (ε:ℝ)*((catalog).entries.attach.map (spending f eps)).sum≤4352*(NativeMemoryGraft.sourceCount q:ℝ) := by
  apply le_trans _ (NativeMountedExteriorBudget.floor f eps)
  apply mul_le_mul_of_nonneg_left _ ε.coe_nonneg
  exact List.sum_le_sum (fun a _ => paid_le f eps a)

end UndirectedSSSP.NativeMountedExteriorPayments
