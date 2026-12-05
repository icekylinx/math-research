import NativeAssignedAnchorShortcuts
import NativeSoftBodyPacketSites

/-! Crossing a contiguous physical subtree takes at most two edges of
the complete sparse callback word. The list count includes each
occurrence of a repeated handle and every edge of the actual DFS tape. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedPacketSeams
open NativeCappedForest (ClockTree)
open AffordablePlacement (Container)
open MarkTree (Site)
open NativeReserveMetricBounds (names)
open NativeAssignedAnchorShortcuts (dated)
open NativeAdjacentBoundaries (edges)
variable {A : Type}

def bit {t : ClockTree} (c : Container t) (x : Site t) : Bool := by
  classical exact decide (c.Holds x)

private def tape {t : ClockTree} (label : Site t→Option A) (tag : Site t→Bool) :=
  (NativeOldFibers.leaves t).filterMap fun x=>(label x).map (fun _=>tag x)

private theorem join_tape {l r : ClockTree} {w : ℝ} (label : Site (.join l w r)→Option A)
    (tag : Site (.join l w r)→Bool) :
    tape label tag=tape (label ∘ Site.left) (tag ∘ Site.left)++tape (label ∘ Site.right) (tag ∘ Site.right) := by
  simp only [tape,NativeOldFibers.leaves,List.filterMap_append,List.filterMap_map,Function.comp_def]

private theorem mono_tape {X : Type} (xs : List X) (f : X→Option A) (v : Bool) :
    ∃k,xs.filterMap (fun x=>(f x).map (fun _=>v))=List.replicate k v := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨k,eq⟩ := ih
    cases h : f x with
    | none => exact ⟨k,by simp [h,eq]⟩
    | some a => exact ⟨k+1,by simp [h,eq,List.replicate_succ]⟩

private theorem runs {t : ClockTree} (c : Container t) (label : Site t→Option A) :
    ∃l m r,tape label (bit c)=List.replicate l false++List.replicate m true++List.replicate r false := by
  classical
  induction c with
  | @here t =>
    have yes : bit (Container.here (tree:=t))=fun _=>true := by funext x;simp [bit,Container.Holds]
    rw [yes]
    obtain ⟨k,eq⟩ := mono_tape (NativeOldFibers.leaves t) label true
    exact ⟨0,k,0,by simpa [tape] using eq⟩
  | @left T w U c ih =>
    obtain ⟨a,b,d,old⟩ := ih (label ∘ Site.left)
    have hit : bit (Container.left (r:=U) (w:=w) c) ∘ Site.left=bit c := by
      funext x;simp [Function.comp_def,bit,Container.Holds]
    have miss : bit (Container.left (r:=U) (w:=w) c) ∘ Site.right=fun _=>false := by
      funext x;simp [Function.comp_def,bit,Container.Holds]
    obtain ⟨k,extra⟩ := mono_tape (NativeOldFibers.leaves U) (label ∘ Site.right) false
    refine ⟨a,b,d+k,?_⟩
    rw [join_tape,hit,miss,old]
    change _++((NativeOldFibers.leaves U).filterMap _)=_
    rw [extra,List.replicate_add]
    simp only [List.append_assoc]
  | @right T w U c ih =>
    obtain ⟨a,b,d,old⟩ := ih (label ∘ Site.right)
    have miss : bit (Container.right (l:=T) (w:=w) c) ∘ Site.left=fun _=>false := by
      funext x;simp [Function.comp_def,bit,Container.Holds]
    have hit : bit (Container.right (l:=T) (w:=w) c) ∘ Site.right=bit c := by
      funext x;simp [Function.comp_def,bit,Container.Holds]
    obtain ⟨k,extra⟩ := mono_tape (NativeOldFibers.leaves T) (label ∘ Site.left) false
    refine ⟨k+a,b,d,?_⟩
    rw [join_tape,hit,miss,old]
    change ((NativeOldFibers.leaves T).filterMap _)++_=_
    rw [extra,List.replicate_add]
    simp only [List.append_assoc]

private def walk (p : Bool) : List Bool→Nat
  | []=>0
  | x::xs=>(if p!=x then 1 else 0)+walk x xs

private theorem constant (b : Bool) (n : Nat) (tail : List Bool) :
    walk b (List.replicate n b++tail)=walk b tail := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,walk] using ih

private theorem middle (l m r : Nat) :
    walk false (List.replicate l false++List.replicate m true++List.replicate r false)≤2 := by
  have idle (v : Bool) (k : Nat) : walk v (List.replicate k v)=0 := by
    simpa only [List.append_nil,walk] using constant v k []
  simp only [List.append_assoc,constant]
  cases m <;> cases r <;> simp [List.replicate_succ,walk,constant,idle]

private theorem tail_count {X : Type} (f : X→Bool) (x : X) (xs : List X) :
    (((x::xs).zip xs).countP (fun a=>f a.1!=f a.2))=walk (f x) (xs.map f) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.zip_cons_cons,List.countP_cons,List.map_cons,walk]
    rw [ih] <;> split <;> omega

private theorem zip_bound {X : Type} (f : X→Bool) (xs : List X) :
    (xs.zip xs.tail).countP (fun a=>f a.1!=f a.2)≤walk false (xs.map f) := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    change (((x::xs).zip xs).countP _ )≤_
    rw [tail_count]
    simp only [List.map_cons,walk]
    omega

theorem dated_crossings {t : ClockTree} (c : Container t) (label : Site t→Option A) :
    (edges t (dated label)).countP (fun e=>bit c e.2.1.1!=bit c e.2.2.1)≤2 := by
  let f := fun a : Site t×A=>bit c a.1
  let ls := names t (dated label)
  have count {Y : Type} (xs : List (ℝ×Y×Y)) (g : Y×Y→Bool) :
      xs.countP (fun e=>g e.2)=(xs.map Prod.snd).countP g := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.countP_cons,List.map_cons,ih]
  have read : ls.map f=tape label (bit c) := by
    rw [show ls=(NativeOldFibers.leaves t).filterMap (dated label) from NativeAssignedAnchorShortcuts.word _ _]
    simp only [List.map_filterMap,tape]
    apply congrArg (fun g=>(NativeOldFibers.leaves t).filterMap g)
    funext x
    cases h : label x <;> simp [dated,h,f]
  obtain ⟨l,m,r,eq⟩ := runs c label
  calc
    _=(ls.zip ls.tail).countP (fun e=>f e.1!=f e.2) := by
      rw [count (edges t (dated label)) (fun e=>f e.1!=f e.2),NativeAdjacentBoundaries.partition]
    _≤walk false (ls.map f) := zip_bound f ls
    _≤2 := by rw [read,eq];exact middle _ _ _

end UndirectedSSSP.NativeAssignedPacketSeams
