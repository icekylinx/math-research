import NativeSplitBlocks

/-! Fixed-depth split--findmin on actual nested arrays. The first
interior cut detaches an intact block from the upper proxy tape at both
of its ends. A decrease reaches one physical handle at each remaining
depth. Queries inspect two endpoint fragments and one intact interior
winner, following the latter to its original leaf. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitBank

open NativeSplitRegisters (Price put)
open NativeSplitService (Pool Run)
open NativeSplitBase (origin)
open NativeSplitBlocks (inner outer Index Block Slot block slot embed last next)

structure Layer (h : Nat) (Child : Type) where
  upper : Pool (outer h)
  lower : Vector Child (2^(outer h))
  broken : Vector Bool (2^(outer h))

def Bank : Nat → Nat → Type
  | 0,h => Pool h
  | k+1,h => Layer h (Bank k (inner h))

structure Built (k h : Nat) where
  bank : Bank k h
  best : Price

/-- Initialization carries each child's computed minimum upwards once. -/
def fill : (k h : Nat) → Vector Price (2^h) → Built k h
  | 0,h,values =>
    let p := NativeSplitService.initial h values
    ⟨p,(NativeSplitService.find p (origin h)).2⟩
  | k+1,h,values =>
    let children := Vector.ofFn fun b : Block h =>
      fill k (inner h) (Vector.ofFn fun i : Slot h => values.get (embed b i))
    let p := NativeSplitService.initial (outer h) (children.map Built.best)
    ⟨⟨p,children.map Built.bank,Vector.replicate (2^(outer h)) false⟩,
      (NativeSplitService.find p (origin (outer h))).2⟩

def price : (k h : Nat) → Bank k h → Index h → Price
  | 0,_,p,i => p.tape.cells.regs.price.get i
  | k+1,h,p,i => price k (inner h) (p.lower.get (block i)) (slot i)

def lower : (k h : Nat) → Bank k h → Index h → ℝ → Run (Bank k h)
  | 0,_,p,i,v => ⟨NativeSplitService.lower p i v,1⟩
  | k+1,h,p,i,v =>
    let b := block i
    let child := lower k (inner h) (p.lower.get b) (slot i) v
    let parent := if p.broken.get b then p.upper else NativeSplitService.lower p.upper b v
    ⟨{p with upper:=parent,lower:=put p.lower b child.state},2+child.work⟩

def fence (p : Pool h) (b : Index h) : Run (Pool h) :=
  let before := NativeSplitService.cut p b
  match next b with
  | none => before
  | some j =>
    let after_ := NativeSplitService.cut before.state j
    ⟨after_.state,before.work+after_.work⟩

def cut : (k h : Nat) → Bank k h → Index h → Run (Bank k h)
  | 0,_,p,i => NativeSplitService.cut p i
  | k+1,h,p,i =>
    let b := block i
    let j := slot i
    if j.val=0 then
      let out := NativeSplitService.cut p.upper b
      ⟨{p with upper:=out.state},1+out.work⟩
    else
      let child := cut k (inner h) (p.lower.get b) j
      let parent := if p.broken.get b then ⟨p.upper,0⟩ else fence p.upper b
      ⟨⟨parent.state,put p.lower b child.state,put p.broken b true⟩,1+parent.work+child.work⟩

abbrev Winner (h : Nat) := Index h × Price

def lift (b : Block h) (r : Winner (inner h)) : Winner h := (embed b r.1,r.2)

def lesser (a b : Winner h) : Winner h := if a.2≤b.2 then a else b

/-- Both endpoints are inclusive. They are supplied by the caller's
current interval record. If the endpoints straddle an intact interior,
its upper minimum can also belong to a wholly included endpoint block. -/
def query : (k h : Nat) → Bank k h → Index h → Index h → Run (Winner h)
  | 0,_,p,a,_ => ⟨NativeSplitService.find p a,1⟩
  | k+1,h,p,a,z =>
    let first := block a
    let final := block z
    if first=final then
      let got := query k (inner h) (p.lower.get first) (slot a) (slot z)
      ⟨lift first got.state,1+got.work⟩
    else
      let left := query k (inner h) (p.lower.get first) (slot a) (last (inner h))
      let right := query k (inner h) (p.lower.get final) (origin (inner h)) (slot z)
      let ends := lesser (lift first left.state) (lift final right.state)
      if between : first.val+1<final.val then
        let j : Block h := ⟨first.val+1,between.trans final.isLt⟩
        let b := (NativeSplitService.find p.upper j).1
        let inside := query k (inner h) (p.lower.get b) (origin (inner h)) (last (inner h))
        ⟨lesser ends (lift b inside.state),4+left.work+right.work+inside.work⟩
      else ⟨ends,2+left.work+right.work⟩

def queryLimit : Nat → Nat
  | 0 => 1
  | k+1 => 4+3*queryLimit k

theorem query_work (k h : Nat) (p : Bank k h) (a z : Index h) :
    (query k h p a z).work≤queryLimit k := by
  induction k generalizing h with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [query,queryLimit]
    split
    · have limit := ih (inner h) (p.lower.get (block a)) (slot a) (slot z)
      dsimp only
      omega
    · have left := ih (inner h) (p.lower.get (block a)) (slot a) (last (inner h))
      have right := ih (inner h) (p.lower.get (block z)) (origin (inner h)) (slot z)
      split
      · rename_i between
        let j : Block h := ⟨(block a).val+1,between.trans (block z).isLt⟩
        have inside := ih (inner h) (p.lower.get (NativeSplitService.find p.upper j).1) (origin (inner h)) (last (inner h))
        dsimp only [j] at inside
        dsimp only
        omega
      · dsimp only;omega

theorem lower_work (k h : Nat) (p : Bank k h) (i : Index h) (v : ℝ) :
    (lower k h p i v).work=2*k+1 := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih => simp only [lower,ih];omega

end UndirectedSSSP.NativeSplitBank
