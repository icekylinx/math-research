import NativeAssignedAtomPacketRates

/-! The actual forest has one ordinal and one physical pocket site for
each installed atom. Equal atom receipts therefore force the same full
preplacement owner, even when the compared roots initially differ. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedPocketPositions
open NativeZeroGraft (Shell groups plain item)
open NativeMergeHierarchy (Tree)
open NativeGraftedClocks (Root Zone Forest)
open MarkTree (Site)
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)

private theorem present {A : Type*} {xs : List A} {j : Nat} {v : A} (read : xs[j]?=some v) : v∈xs := by
  induction xs generalizing j with
  | nil => simp at read
  | cons a xs ih =>
    cases j with
    | zero => exact List.mem_cons.mpr (.inl (Option.some.inj read).symm)
    | succ j => exact List.mem_cons_of_mem _ (ih (j:=j) read)

private theorem sameIndex {A B : Type*} (labels : A→List B) (xs : List A) (clean : (xs.flatMap labels).Nodup)
    {i j : Nat} {a b : A} (first : xs[i]?=some a) (last : xs[j]?=some b)
    (v : B) (ha : v∈labels a) (hb : v∈labels b) : i=j := by
  induction xs generalizing i j with
  | nil => simp at first
  | cons x xs ih =>
    obtain ⟨_,rest,apart⟩:=List.nodup_append.mp clean
    cases i with
    | zero =>
      obtain rfl := Option.some.inj first
      cases j with
      | zero => rfl
      | succ j => exact (apart v ha v (List.mem_flatMap.mpr ⟨b,present (xs:=xs) (j:=j) last,hb⟩) rfl).elim
    | succ i =>
      cases j with
      | zero =>
        obtain rfl := Option.some.inj last
        exact (apart v hb v (List.mem_flatMap.mpr ⟨a,present (xs:=xs) (j:=i) first,ha⟩) rfl).elim
      | succ j => exact congrArg Nat.succ (ih rest first last)

private theorem sameSite {A B : Type*} (labels : A→List B) (s : Shell A)
    (clean : ((groups s).flatMap labels).Nodup) (x y : Site (plain s)) (v : B)
    (left : v∈labels (item s x)) (right : v∈labels (item s y)) : x=y := by
  induction s with
  | pocket a => cases x;cases y;rfl
  | branch l w r il ir =>
    have both : (((groups l).flatMap labels)++((groups r).flatMap labels)).Nodup := by
      simpa only [groups,List.flatMap_append] using clean
    obtain ⟨low,high,apart⟩ := List.nodup_append.mp both
    cases x with
    | left x =>
      cases y with
      | left y => exact congrArg Site.left (il low x y left right)
      | right y => exact (apart v (List.mem_flatMap.mpr ⟨_,NativeZeroGraft.present l x,left⟩) v
          (List.mem_flatMap.mpr ⟨_,NativeZeroGraft.present r y,right⟩) rfl).elim
    | right x =>
      cases y with
      | left y => exact (apart v (List.mem_flatMap.mpr ⟨_,NativeZeroGraft.present l y,right⟩) v
          (List.mem_flatMap.mpr ⟨_,NativeZeroGraft.present r x,left⟩) rfl).elim
      | right y => exact congrArg Site.right (ir high x y left right)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit p idx ε} (f : Forest b)
local notation "parts" => NativeBufferedForest.run q limit
local notation "keys" => fun z : Zone b => z.raw.leaves

private theorem leaves (r : Root b) : ((groups r.shell).flatMap keys)=r.raw.leaves := by
  calc
    _ = ((groups r.shell).map Zone.raw).flatMap Tree.leaves := by simp only [List.flatMap_map,Function.comp_def]
    _ = _ := by rw [r.pockets,NativeForestVolume.cut_names]

private theorem forest : (f.roots.toList.flatMap (fun r=>r.raw.leaves)).Nodup := by
  have eq : f.roots.toList.flatMap (fun r=>r.raw.leaves)=(parts).flatMap Tree.leaves := by
    simp only [←f.sources,List.flatMap_map,Function.comp_def]
  exact eq ▸ (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)

theorem root {i j : Fin f.roots.size} (x : Site (plain f.roots[i].shell)) (y : Site (plain f.roots[j].shell))
    (same : item f.roots[i].shell x=item f.roots[j].shell y) : i=j := by
  let v := (NativeCertificateOrder.start (item f.roots[i].shell x).raw).val
  have seen := (NativeCertificateOrder.start (item f.roots[i].shell x).raw).property
  have atX : v∈f.roots[i].raw.leaves := by
    rw [←leaves]
    exact List.mem_flatMap.mpr ⟨_,NativeZeroGraft.present _ x,seen⟩
  have atY : v∈f.roots[j].raw.leaves := by
    rw [←leaves]
    exact List.mem_flatMap.mpr ⟨_,NativeZeroGraft.present _ y,by rw [←same];exact seen⟩
  apply Fin.ext
  have read (k : Fin f.roots.size) : f.roots.toList[k.val]?=some f.roots[k] := by simp [k.isLt]
  exact sameIndex _ f.roots.toList (forest f) (read i) (read j) v atX atY

theorem site (i : Fin f.roots.size) (x y : Site (plain f.roots[i].shell))
    (same : item f.roots[i].shell x=item f.roots[i].shell y) : x=y := by
  have seen := (NativeCertificateOrder.start (item f.roots[i].shell x).raw).property
  have all := (List.nodup_flatMap.mp (forest f)).1 f.roots[i] (Array.getElem_mem_toList i.isLt)
  rw [←leaves] at all
  let v := (NativeCertificateOrder.start (item f.roots[i].shell x).raw).val
  have second : v∈(item f.roots[i].shell y).raw.leaves := by rw [←same];exact seen
  exact sameSite keys f.roots[i].shell all x y v seen second

end UndirectedSSSP.NativeAssignedPocketPositions
