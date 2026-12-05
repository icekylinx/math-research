import NativeSoftBodyMeasuredFrames

/-! The accounting laws compose the numerical field carried by the live
auxiliary evaluator. A later action sees both the actual physical return
value and the incremented counter of its earlier sibling. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyAuxCharges
open NativeCappedAuxSweep (Action Context)
open NativeSoftBodyMeasuredFrames (carrying)
variable {K U X Y : Type} {ctx : Context K U} {k : K}

def Pays {see : X→K} {ref : X} (op : Action (carrying ctx) k see ref) (debit : Nat) :=
  ∀(u : U) (n : Nat),ctx.ready k u → ctx.allowed (see ref) →
    (op.eval (u,n)).2.2=n+debit

theorem pure (see : X→K) (x : X) :
    Pays (NativeCappedAuxSweep.pure (ctx:=carrying ctx) see x) 0 := by
  intro u n _ _
  rfl

theorem lift {see : X→K} {ref : X} (op : Action ctx k see ref) :
    Pays (NativeSoftBodyMeasuredFrames.lift op) 0 := by
  intro u n _ _
  rfl

theorem count (d : Nat) : Pays (NativeSoftBodyMeasuredFrames.count ctx d k) d := by
  intro u n _ _
  rfl

theorem rebase {a b : K} {see : X→K} {ref : X} (eq : a=b) (op : Action (carrying ctx) a see ref)
    {d : Nat} (paid : Pays op d) : Pays (NativeCappedAuxSweep.rebase eq op) d := by
  cases eq
  exact paid

theorem redirect {see : X→K} {x y : X} (op : Action (carrying ctx) k see x) (eq : x=y)
    {d : Nat} (paid : Pays op d) : Pays (NativeSoftBodyMeasuredFrames.redirect op eq) d := by
  intro u n good allow
  exact paid u n good (eq.symm ▸ allow)

theorem bind {see : X→K} {ref : X} {last : Y→K} {out : X→Y}
    (first : Action (carrying ctx) k see ref) (next : ∀v,Action (carrying ctx) (see v) last (out v))
    {d : Nat} {e : X→Nat} (head : Pays first d) (tail : ∀v,Pays (next v) (e v)) :
    Pays (NativeCappedAuxSweep.bind first next) (d+e ref) := by
  intro u n good allow
  have prior := (next ref).prior allow
  obtain ⟨atRef,ready⟩ := first.correct (u,n) good prior
  have h := head u n good prior
  change (((next (first.eval (u,n)).1).eval (first.eval (u,n)).2).2).2=_
  rw [atRef]
  have later := tail ref (first.eval (u,n)).2.1 (first.eval (u,n)).2.2 ready allow
  rw [later,h,Nat.add_assoc]

theorem bindAt {see : X→K} {ref : X} {last : Y→K} {out : X→Y}
    (first : Action (carrying ctx) k see ref) (next : ∀v,Action (carrying ctx) (see v) last (out v))
    {d : Nat} {e : Nat} (head : Pays first d) (tail : Pays (next ref) e) :
    Pays (NativeCappedAuxSweep.bind first next) (d+e) := by
  intro u n good allow
  have prior := (next ref).prior allow
  obtain ⟨atRef,ready⟩ := first.correct (u,n) good prior
  have h := head u n good prior
  change (((next (first.eval (u,n)).1).eval (first.eval (u,n)).2).2).2=_
  rw [atRef]
  have later := tail (first.eval (u,n)).2.1 (first.eval (u,n)).2.2 ready allow
  rw [later,h,Nat.add_assoc]

theorem map {see : X→K} {ref : X} (op : Action (carrying ctx) k see ref)
    (last : Y→K) (f : X→Y) (eq : ∀v,last (f v)=see v) {d : Nat} (paid : Pays op d) :
    Pays (NativeCappedAuxSweep.map op last f eq) d := by
  have children (v : X) : Pays ((eq v) ▸ NativeCappedAuxSweep.pure (ctx:=carrying ctx) last (f v)) 0 :=
    rebase (eq v) _ (pure last (f v))
  simpa only [Nat.add_zero] using
    (bind (e:=fun _ => 0) op (fun v => (eq v) ▸ NativeCappedAuxSweep.pure last (f v)) paid children)

end UndirectedSSSP.NativeSoftBodyAuxCharges
