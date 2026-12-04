import NativeCertificateSplice

/-! Compile a physical DFS splice plan to a single direct-address
successor vector. The main and child traversals share the same array.
Each leaf is written once; each bridge reads once and writes twice. -/

namespace UndirectedSSSP.NativeCertificatePointers
open NativeCertificateTrace (Trace)
open NativeCertificateSplice (Ends Chain Represents beginAt readout)
variable {n : Nat}

inductive Plan (n : Nat) where
  | leaf (x : Fin n)
  | bridge (main : Plan n) (atSite : Fin n) (child : Plan n)

namespace Plan

def order : Plan n → List (Fin n)
  | .leaf x => [x]
  | .bridge main x child => Trace.insertAfter x child.order main.order

def Sound : Plan n → Prop
  | .leaf _ => True
  | .bridge p x q => p.Sound ∧ q.Sound ∧ x∈p.order ∧ (p.order++q.order).Nodup

def leaves : Plan n → Nat
  | .leaf _ => 1
  | .bridge p _ q => p.leaves+q.leaves

def bridges : Plan n → Nat
  | .leaf _ => 0
  | .bridge p _ q => 1+p.bridges+q.bridges

end Plan

abbrev Table (n : Nat) := Vector (Option (Fin n)) n

structure Result (n : Nat) where
  next : Table n
  ends : Ends (Fin n)
  reads : Nat
  writes : Nat
  length : Nat

def put (tab : Table n) (x : Fin n) (value : Option (Fin n)) := tab.set x.val value x.isLt

private theorem put_get (tab : Table n) (x y : Fin n) (v : Option (Fin n)) :
    (put tab x v).get y=if y=x then v else tab.get y := by
  change (tab.set x.val v x.isLt)[y.val]=_
  rw [Vector.getElem_set]
  simp only [Fin.val_inj]
  by_cases h : y=x
  · subst y; simp
  · simp [h,Ne.symm h]; rfl

def emit : Plan n → Table n → Result n
  | .leaf x,table => ⟨put table x none,⟨x,x⟩,0,1,1⟩
  | .bridge p atSite q,table =>
    let left := emit p table
    let right := emit q left.next
    let suffix := right.next.get atSite
    let first := put right.next atSite (some right.ends.first)
    let next := put first right.ends.last suffix
    let last := if suffix.isNone then right.ends.last else left.ends.last
    ⟨next,⟨left.ends.first,last⟩,left.reads+right.reads+1,left.writes+right.writes+2,left.length+right.length⟩

theorem counts (p : Plan n) (tab : Table n) :
    let r := emit p tab
    r.reads=p.bridges ∧ r.writes=p.leaves+2*p.bridges ∧ r.length=p.leaves := by
  induction p generalizing tab with
  | leaf => exact ⟨rfl,rfl,rfl⟩
  | bridge p x q ip iq =>
    have hp := ip tab
    have hq := iq (emit p tab).next
    simp only [emit,Plan.bridges,Plan.leaves]
    exact ⟨by omega,by omega,by omega⟩

private theorem insert_perm {A : Type*} [DecidableEq A] (x : A) (ys xs : List A) (found : x∈xs) :
    (Trace.insertAfter x ys xs).Perm (xs++ys) := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases eq : b=x
    · simp only [Trace.insertAfter,ite_eq_left eq,List.cons_append,List.perm_cons]
      exact List.perm_append_comm
    · simp only [Trace.insertAfter,ite_eq_right eq,List.cons_append,List.perm_cons]
      exact ih ((List.mem_cons.mp found).resolve_left (Ne.symm eq))

theorem length (p : Plan n) (h : p.Sound) : p.order.length=p.leaves := by
  induction p with
  | leaf => rfl
  | bridge p x q ip iq =>
    rw [Plan.order,(insert_perm x q.order p.order h.2.2.1).length_eq,List.length_append,ip h.1,iq h.2.1,Plan.leaves]

theorem correct (p : Plan n) (ok : p.Sound) (tab : Table n) :
    let r := emit p tab
    Represents r.next.get p.order r.ends ∧ ∀x∉p.order,r.next.get x=tab.get x := by
  induction p generalizing tab with
  | leaf x =>
    exact ⟨⟨rfl,rfl,by simp [emit,Plan.order,Chain,beginAt,put_get]⟩,
      fun y absent => by simp [emit,put_get,show y≠x by simpa [Plan.order] using absent]⟩
  | bridge p x q ip iq =>
    let m := emit p tab
    let c := emit q m.next
    have left := ip ok.1 tab
    have child := iq ok.2.1 m.next
    have entries := insert_perm x q.order p.order ok.2.2.1
    have away (y : Fin n) (h : y∈p.order) : y∉q.order := fun other => (List.nodup_append.mp ok.2.2.2).2.2 y h y other rfl
    have unchanged (y : Fin n) (hy : y∈p.order) : c.next.get y=m.next.get y := child.2 y (away y hy)
    have main : Represents c.next.get p.order m.ends := ⟨left.1.front,left.1.back,NativeCertificateSplice.transfer left.1.links unchanged⟩
    have rewire (y : Fin n) : (emit (.bridge p x q) tab).next.get y=NativeCertificateSplice.spliceGet c.next.get x c.ends y := by
      simp only [emit,put_get,NativeCertificateSplice.spliceGet,c,m]
    have spliced := NativeCertificateSplice.splice main child.1 ok.2.2.2 x ok.2.2.1
    refine ⟨⟨spliced.front,spliced.back,NativeCertificateSplice.transfer spliced.links (fun y _ => rewire y)⟩,?_⟩
    intro y outside
    have gone : y∉p.order++q.order := fun h => outside (entries.mem_iff.mpr h)
    have gl : y∉p.order := fun h => gone (List.mem_append_left _ h)
    have gr : y∉q.order := fun h => gone (List.mem_append_right _ h)
    have differs : y≠x := fun eq => gl (eq ▸ ok.2.2.1)
    have lastIn : c.ends.last∈q.order := by
      obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp child.1.back
      rw [eq]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have notLast : y≠c.ends.last := fun eq => gr (eq ▸ lastIn)
    rw [rewire]
    simpa only [NativeCertificateSplice.spliceGet,ite_eq_right differs,ite_eq_right notLast] using (child.2 y gr).trans (left.2 y gl)

/-- The loop executes one successor-vector read per emitted vertex. -/
def visits (plan : Plan n) :=
  let r := emit plan (Vector.replicate n none)
  readout r.next.get r.length (some r.ends.first)

theorem visits_exact (p : Plan n) (h : p.Sound) : visits p=p.order := by
  let tab : Table n := Vector.replicate n none
  let r := emit p tab
  have rep := (correct p h tab).1
  have len : r.length=p.order.length := (counts p tab).2.2.trans (length p h).symm
  change readout r.next.get r.length (some r.ends.first)=_
  rw [len,←rep.front]
  exact NativeCertificateSplice.readout_exact _ _ rep.links

end UndirectedSSSP.NativeCertificatePointers
