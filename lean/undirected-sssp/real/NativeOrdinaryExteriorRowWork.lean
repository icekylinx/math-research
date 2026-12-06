import NativeOrdinaryExteriorRows
import NativeIntegerBuckets

/-! Every directed original input incidence is inspected by at most
four ordinary tail copies across the entire positive packet roster. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryExteriorRowWork
open scoped NNReal BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom Atom flags representative)
open NativeOrdinaryExteriorRows (fromSite entries)
set_option quotPrecheck false
set_option maxHeartbeats 550000
variable {n m h : Nat} (P : Input n m h)
local notation "groups" => NativeBareComponents.groups P.edges (flags P)
def degree (x : Fin n) := ((OriginalRows.build P.edges).get x).length
def mass (a : Atom P) := (((groups).get a).map (degree P)).sum

private theorem sum (xs : List A) (f : A→Nat) : (∑i : Fin xs.length,f (xs.get i))=(xs.map f).sum := by
  let g (i : Fin xs.length) := f (xs.get i)
  have eq : ((List.finRange xs.length).map g).sum=∑i,g i := by
    rw [←List.sum_toFinset _ (List.nodup_finRange xs.length),List.toFinset_finRange]
  change (∑i,g i)=_
  rw [←eq,List.finRange,List.map_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

theorem total : (∑a : Atom P,mass P a)=2*m := by
  let order := NativeIntegerBuckets.order (atom P) (List.finRange n)
  have flat : ∀as_ : List (Atom P),((as_.flatMap (groups).get).map (degree P)).sum=(as_.map (mass P)).sum := by
    intro as_
    induction as_ with
    | nil => rfl
    | cons a as_ ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih,mass]
  have all := (NativeIntegerBuckets.perm (atom P) (List.finRange n)).map (degree P)
  have balance : ((order.map (degree P)).sum) = ((List.finRange n).map (degree P)).sum := all.sum_eq
  rw [←List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange] at balance
  calc _ = (((List.finRange _).map (mass P)).sum) := by rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
       _ = (order.map (degree P)).sum := (flat _).symm
       _ = 2*m := balance.trans (OriginalRows.row_mass P.edges)

variable (r : Packet P) (i : Fin (r.2.tail.length+1))
local notation "anchor" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P anchor
local notation "V" => NativeBranchAtomPrograms.vertices P child
local notation "home" => NativeBranchAtomPrograms.site P child

theorem site (x : Fin V) : (fromSite P r i x).length≤4*degree P (home x) := by
  let darts := (OriginalRows.build P.edges).get (home x)
  let produce := fun (z : {z // z∈darts}) =>
    if selected : (flags P).get z.val.2=false then (LocalCopies.copies x).attach.map (fun c =>
      (⟨c.val,z.val.1,z.val.2,by rw [(LocalCopies.copies_mem _ _).mp c.property];exact (OriginalRows.incidence P.edges _ _ _).mp z.property,selected⟩ :
        NativeOrdinaryExteriorRows.Dart P r i)) else []
  have bound (xs : List {z // z∈darts}) : (xs.flatMap produce).length≤4*xs.length := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      have each : (produce z).length≤4 := by dsimp only [produce];split <;> simp [LocalCopies.copies]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  simpa only [fromSite,produce,darts,degree,List.length_attach] using bound darts.attach

theorem packet : (entries P r i).length≤4*mass P child := by
  have bound (xs : List (Fin V)) : (xs.flatMap (fromSite P r i)).length≤4*(xs.map (fun x => degree P (home x))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,mul_add]
      exact Nat.add_le_add (site P r i x) ih
  have cost := bound (List.finRange V)
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at cost
  have eq : (∑j : Fin V,degree P (home j))=mass P child := sum ((groups).get child) (degree P)
  exact eq ▸ cost

def expense (r : Packet P) := ∑i : Fin (r.2.tail.length+1),(entries P r i).length

private theorem unique : ((rows P).flatMap (fun r => r.2.sites.map (atom P))).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro r seen
    apply List.pairwise_map.mpr
    apply (NativeBranchPieceAccess.order P r seen).imp_of_mem
    intro u v hu hv ne eq
    have left := ((NativeBranchPieceCalendars.members P seen u).mp hu).1
    have right := ((NativeBranchPieceCalendars.members P seen v).mp hv).1
    exact ne (left.symm.trans ((congrArg (representative P) eq).trans right))
  · apply (List.pairwise_map.mp (NativeBranchPieceEvents.unique P)).imp_of_mem
    intro r s hr hs ne
    apply List.disjoint_left.mpr
    intro k left right
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp left
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp right
    have u := (NativeBranchPieceCalendars.members P hr x).mp hx
    have v := (NativeBranchPieceCalendars.members P hs y).mp hy
    have same := u.1.symm.trans ((congrArg (representative P) (eq.trans ey.symm)).trans v.1)
    exact ne (u.2.1.symm.trans (same ▸ v.2.1))

theorem owned_budget (prices : Atom P→Nat) :
    ((rows P).map (fun r => ∑i : Fin (r.2.tail.length+1),
      prices (atom P ((NativeBranchPieceChildren.anchors P r).get i)))).sum≤∑a,prices a := by
  let roster := fun r : Packet P => r.2.sites.map (atom P)
  have flatten (rs : List (Packet P)) : (rs.map (fun r => ∑i : Fin (r.2.tail.length+1),
      prices (atom P ((NativeBranchPieceChildren.anchors P r).get i)))).sum=((rs.flatMap roster).map prices).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
      apply congrArg (·+_)
      simp only [roster,List.map_map,Function.comp_def]
      exact sum r.2.sites (fun x => prices (atom P x))
  rw [flatten,←List.sum_toFinset _ (unique P)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem children : ((rows P).flatMap (fun r => r.2.sites)).length≤n := by
  have disjoint : ((rows P).flatMap (fun r => r.2.sites)).Nodup := by
    apply List.Nodup.of_map (atom P)
    simpa only [List.map_flatMap] using unique P
  simpa only [Fintype.card_fin] using disjoint.length_le_card

theorem volume : ((rows P).map (expense P)).sum≤8*m := by
  let collect := fun r : Packet P => r.2.sites.map (atom P)
  have part (r : Packet P) : expense P r≤4*((collect r).map (mass P)).sum := by
    apply (Finset.sum_le_sum (fun i _ => packet P r i)).trans
    rw [←Finset.mul_sum,List.map_map]
    apply Nat.mul_le_mul_left
    exact (sum r.2.sites (fun x => mass P (atom P x))).le
  have aggregate (rs : List (Packet P)) : (rs.map (expense P)).sum≤4*((rs.flatMap collect).map (mass P)).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,mul_add]
      exact Nat.add_le_add (part r) ih
  have all := aggregate (rows P)
  rw [←List.sum_toFinset _ (unique P)] at all
  have cap := Finset.sum_le_sum_of_subset (f:=mass P) (Finset.subset_univ (((rows P).flatMap collect).toFinset))
  rw [total] at cap
  exact (all.trans (Nat.mul_le_mul_left 4 cap)).trans_eq (by omega)

end UndirectedSSSP.NativeOrdinaryExteriorRowWork
