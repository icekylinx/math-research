import NativeCertificatePointers

/-! A linear traversal indexes the *merge* tree's leaf intervals. They
are used only for deciding which side contains the current physical
entry. The scheduled order is instead decoded from the real bridge
endpoint successor splices. Tables can be threaded across forest roots. -/

namespace UndirectedSSSP.NativeCertificateCompile
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTour (Certificate)
open NativeCertificatePointers (Plan)
open NativeCertificateSplice (readout)
open OriginalOutput (Graph)
open scoped NNReal
variable {n : Nat} {I W V J : Type*}

inductive Shape : Tree n I W → Type _ where
  | leaf (x : Fin n) : Shape (.leaf x)
  | fork {l r : Tree n I W} {e : Link n I W} (left : Shape l) (divide : Nat) (right : Shape r) : Shape (.join l e r)

structure Index (t : Tree n I W) where
  shape : Shape t
  stop : Nat
  slots : Vector Nat n
  leaves : Nat
  forks : Nat

def build : (t : Tree n I W) → Nat → Vector Nat n → Index t
  | .leaf x,base,slots => ⟨.leaf x,base+1,slots.set x.val base x.isLt,1,0⟩
  | .join l _ r,base,slots =>
    let left := build l base slots
    let right := build r left.stop left.slots
    ⟨.fork left.shape left.stop right.shape,right.stop,right.slots,left.leaves+right.leaves,1+left.forks+right.forks⟩

def Aligned (rank : Vector Nat n) (base : Nat) : {t : Tree n I W} → Shape t → Prop
  | _,.leaf x => rank.get x=base
  | .join l _ _,.fork a d b => d=base+l.leaves.length ∧ Aligned rank base a ∧ Aligned rank d b

theorem runs (t : Tree n I W) (base : Nat) (slots : Vector Nat n) :
    let idx := build t base slots
    idx.stop=base+t.leaves.length ∧ idx.leaves=t.leaves.length ∧ idx.forks=t.links.length := by
  induction t generalizing base slots with
  | leaf x => simp [build,Tree.leaves,Tree.links]
  | join l e r il ir =>
    have a := il base slots
    have b := ir (build l base slots).stop (build l base slots).slots
    simp only [build,Tree.leaves,List.length_append,Tree.links,List.length_cons]
    exact ⟨by omega,by omega,by omega⟩

private theorem congr {t : Tree n I W} (s : Shape t) (base : Nat) {a b : Vector Nat n} (known : Aligned a base s)
    (same : ∀x∈t.leaves,b.get x=a.get x) : Aligned b base s := by
  induction s generalizing base with
  | leaf x => exact (same x (List.mem_singleton_self _)).trans known
  | fork l d r il ir => exact ⟨known.1,il base known.2.1 (fun x hx => same x (List.mem_append_left _ hx)),
      ir d known.2.2 (fun x hx => same x (List.mem_append_right _ hx))⟩

theorem built (t : Tree n I W) (base : Nat) (slots : Vector Nat n) (clean : t.leaves.Nodup) :
    let idx := build t base slots
    Aligned idx.slots base idx.shape ∧ ∀x∉t.leaves,idx.slots.get x=slots.get x := by
  induction t generalizing base slots with
  | leaf x =>
    refine ⟨Vector.getElem_set_self x.isLt,fun y hy => ?_⟩
    have diff : x≠y := fun eq => hy (eq ▸ List.mem_singleton_self y)
    exact Vector.getElem_set_ne x.isLt y.isLt (fun eq => diff (Fin.ext eq))
  | join l e r il ir =>
    let L := build l base slots
    have unique := List.nodup_append.mp clean
    have a := il base slots unique.1
    have b := ir L.stop L.slots unique.2.1
    have away (x : Fin n) (hx : x∈l.leaves) : x∉r.leaves := fun hr => unique.2.2 x hx x hr rfl
    exact ⟨⟨(runs l base slots).1,congr L.shape _ a.1 (fun x hx => b.2 x (away x hx)),b.1⟩,
      fun x hx => (b.2 x (fun hr => hx (List.mem_append_right _ hr))).trans (a.2 x (fun hl => hx (List.mem_append_left _ hl)))⟩

theorem interval {t : Tree n I W} (s : Shape t) (base : Nat) (rank : Vector Nat n) (aligned : Aligned rank base s)
    (x : Fin n) (member : x∈t.leaves) : base≤rank.get x ∧ rank.get x<base+t.leaves.length := by
  induction s generalizing base with
  | leaf y =>
    obtain rfl := List.mem_singleton.mp member
    change rank.get x=base at aligned
    simp [Tree.leaves,aligned]
  | @fork l r e a d b ia ib =>
    have split := aligned.1
    simp only [Tree.leaves,List.length_append]
    rcases List.mem_append.mp member with hit | hit
    · have left := ia base aligned.2.1 hit
      omega
    · have right := ib d aligned.2.2 hit
      omega

def orient (rank : Vector Nat n) : {t : Tree n I W} → Shape t → Fin n → Plan n
  | _,.leaf x,_ => .leaf x
  | .join _ e _,.fork l d r,z =>
    if rank.get z<d then .bridge (orient rank l z) e.tail (orient rank r e.head)
    else .bridge (orient rank r z) e.head (orient rank l e.tail)

theorem oriented {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V} {t : Tree n I W} (s : Shape t)
    (rank : Vector Nat n) (base : Nat) (aligned : Aligned rank base s) (cert : Certificate G points t)
    (h : t.Joined) (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves) :
    (orient rank s z).Sound ∧ (orient rank s z).order=(cert.tour h z hz).visits := by
  induction s generalizing base z with
  | leaf x =>
    obtain rfl := List.mem_singleton.mp hz
    cases cert
    exact ⟨trivial,rfl⟩
  | @fork l r e a d b ia ib =>
    cases cert with
    | fork L bridge R =>
      have divided := aligned.1
      have unique := List.nodup_append.mp clean
      by_cases inside : z∈l.leaves
      · have side : rank.get z<d := by have pair := interval a base rank aligned.2.1 z inside; omega
        have left := ia base aligned.2.1 L h.2.2.1 unique.1 z inside
        have right := ib d aligned.2.2 R h.2.2.2 unique.2.1 e.head h.2.1
        have lp := L.tour_visits h.2.2.1 z inside
        have rp := R.tour_visits h.2.2.2 e.head h.2.1
        simp only [orient,ite_eq_left side,Plan.Sound,Plan.order,Certificate.tour,dite_eq_left inside,
          NativeCertificateTrace.Trace.splice_visits,NativeCertificateTrace.Trace.excursion_visits,left.2,right.2]
        exact ⟨⟨left.1,right.1,lp.mem_iff.mpr h.1,(lp.append rp).nodup_iff.mpr clean⟩,trivial⟩
      · have home := (List.mem_append.mp hz).resolve_left inside
        have side : ¬rank.get z<d := by have pair := interval b d rank aligned.2.2 z home; omega
        have left := ia base aligned.2.1 L h.2.2.1 unique.1 e.tail h.1
        have right := ib d aligned.2.2 R h.2.2.2 unique.2.1 z home
        have lp := L.tour_visits h.2.2.1 e.tail h.1
        have rp := R.tour_visits h.2.2.2 z home
        simp only [orient,ite_eq_right side,Plan.Sound,Plan.order,Certificate.tour,dite_eq_right inside,
          NativeCertificateTrace.Trace.splice_visits,NativeCertificateTrace.Trace.excursion_visits,left.2,right.2]
        exact ⟨⟨right.1,left.1,rp.mem_iff.mpr h.2.1,((rp.append lp).trans List.perm_append_comm).nodup_iff.mpr clean⟩,trivial⟩

theorem instructions {t : Tree n I W} (s : Shape t) (rank : Vector Nat n) (z : Fin n) :
    (orient rank s z).leaves=t.leaves.length ∧ (orient rank s z).bridges=t.links.length := by
  induction s generalizing z with
  | leaf => exact ⟨rfl,rfl⟩
  | @fork l r e a d b il ir =>
    by_cases side : rank.get z<d
    · have left := il z
      have right := ir e.head
      simp only [orient,ite_eq_left side,Plan.leaves,Plan.bridges,Tree.leaves,Tree.links,List.length_append,List.length_cons]
      omega
    · have left := il e.tail
      have right := ir z
      simp only [orient,ite_eq_right side,Plan.leaves,Plan.bridges,Tree.leaves,Tree.links,List.length_append,List.length_cons]
      omega

def run (t : Tree n I W) (base : Nat) (ranks : Vector Nat n) (next : NativeCertificatePointers.Table n) (z : Fin n) :=
  let idx := build t base ranks
  let plan := orient idx.slots idx.shape z
  let out := NativeCertificatePointers.emit plan next
  (idx.slots,out,readout out.next.get out.length (some out.ends.first))

theorem counts (t : Tree n I W) (base : Nat) (ranks : Vector Nat n) (next : NativeCertificatePointers.Table n)
    (z : Fin n) :
    let out := (run t base ranks next z).2.1
    out.reads=t.links.length ∧ out.writes=t.leaves.length+2*t.links.length ∧ out.length=t.leaves.length := by
  let idx := build t base ranks
  let plan := orient idx.slots idx.shape z
  have tally := NativeCertificatePointers.counts plan next
  have size := instructions idx.shape idx.slots z
  exact ⟨tally.1.trans size.2,tally.2.1.trans (congrArg₂ (·+·) size.1 (congrArg (2*·) size.2)),tally.2.2.trans size.1⟩

theorem exact {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V} (t : Tree n I W)
    (cert : Certificate G points t) (h : t.Joined) (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves)
    (base : Nat) (ranks : Vector Nat n) (next : NativeCertificatePointers.Table n) :
    (run t base ranks next z).2.2=(cert.tour h z hz).visits := by
  let idx := build t base ranks
  let plan := orient idx.slots idx.shape z
  have ok := oriented idx.shape idx.slots base (built t base ranks clean).1 cert h clean z hz
  have rep := (NativeCertificatePointers.correct plan ok.1 next).1
  have len := (NativeCertificatePointers.counts plan next).2.2.trans (NativeCertificatePointers.length plan ok.1).symm
  change readout _ _ _=_
  rw [len,←rep.front,NativeCertificateSplice.readout_exact _ _ rep.links]
  exact ok.2

end UndirectedSSSP.NativeCertificateCompile
