import NativeOrdinaryMailbox

/-! A shared vector of persistent, differently sized piece split banks. An
exterior proposal decreases the actual original head in its owning piece;
initial physical labels are the actual retained-tree path lengths. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWorldBanks
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieces (Piece piece)
open NativeColdPhysical (State)
set_option quotPrecheck false
variable {k : Nat} {F : Fin k→Type}

structure Pages (F : Fin k→Type) where
  data : Vector ((i : Fin k) × F i) k
  named : ∀i,(data.get i).1=i

def pages (f : (i : Fin k)→F i) : Pages F :=
  ⟨Vector.ofFn (fun i => ⟨i,f i⟩),fun i => congrArg Sigma.fst (Vector.getElem_ofFn (f:=fun i => (⟨i,f i⟩ : (j : Fin k) × F j)) i.isLt)⟩

def Pages.read (p : Pages F) (i : Fin k) : F i := p.named i ▸ (p.data.get i).2

def Pages.write (p : Pages F) (i : Fin k) (z : F i) : Pages F :=
  ⟨p.data.set i ⟨i,z⟩,fun j => by
    change ((p.data.set i ⟨i,z⟩)[j.val]).1=j
    rw [Vector.getElem_set]
    split
    next eq => exact Fin.ext eq
    next => exact p.named _⟩

private theorem castRead (y : (l : Fin k) × F l) (i : Fin k) (z : F i) (aligned : y.1=i) (same : y=⟨i,z⟩) :
    aligned ▸ y.2=z := by subst y;rfl

theorem prepared (f : (i : Fin k)→F i) (i : Fin k) : (pages f).read i=f i := castRead _ _ _ _ (Vector.getElem_ofFn i.isLt)

theorem written (p : Pages F) (i : Fin k) (v : F i) : (p.write i v).read i=v := by
  apply castRead
  change (p.data.set i ⟨i,v⟩)[i.val]=_
  simp

theorem other (p : Pages F) (i j : Fin k) (v : F i) (diff : i≠j) : (p.write i v).read j=p.read j := by
  have eq : ((p.write i v).data.get j)=p.data.get j := by
    change (p.data.set i ⟨i,v⟩)[j.val]=p.data[j.val]
    simp [show i.val≠j.val from fun h => diff (Fin.ext h)]
  have heq := (Sigma.mk.inj (show (⟨_,((p.write i v).data.get j).2⟩ : (t : Fin k) × F t)=⟨_,(p.data.get j).2⟩ from eq)).2
  apply eq_of_heq
  exact ((eqRec_heq _ _).trans heq).trans (eqRec_heq _ _).symm

variable {n m h : Nat} (P : Input n m h)
abbrev Physical (a : Piece P) := State (Fin n) (Fin n) (.vertex false) (NativeBranchPieceAccess.height P a)
abbrev Banks := Pages (Physical P)

def mounted : Banks P :=
  let paths := NativeSmallBranchMetrics.table P
  let upper := fun x : Fin n => (paths.get x).length
  let body : PhysicalBusiness.Body (Fin n) := ⟨RawRetirement.emptyBank _ _,some ∘ upper,fun _ => none,[]⟩
  let book : ClosedPhysicalRoot.Book (Fin n) (Fin n) := ⟨body,0,[],[],[]⟩
  let machine := NativePhysicalCalendar.initial (tree:=.vertex false) book (fun x => (upper x:ℝ)) 0
  let handles := NativeBranchPieceAccess.handles P
  pages (fun a => NativeColdPhysical.mount (handles a) machine)

open NativeBranchPieceCalendars (Packet rows)
open NativeColdIntervals (Range)

/-- The initial packet range runs from the first atom's first physical
leaf to the last atom's final leaf. The shared address directory is
prepared once before the packet fold. -/
def scope (extents : (a : Piece P) → Fin n → Range (NativeBranchPieceAccess.height P a)) (r : Packet P) :=
  let sites := NativeBranchPieceChildren.anchors P r
  let first := (extents r.1 (sites.get 0)).first
  let last := (extents r.1 (sites.get (Fin.last r.2.tail.length))).last
  (⟨min first last,max first last,min_le_max⟩ : Range (NativeBranchPieceAccess.height P r.1))

def divide (extents : (a : Piece P) → Fin n → Range (NativeBranchPieceAccess.height P a)) (banks : Banks P) (r : Packet P) :=
  let old := banks.read r.1
  banks.write r.1 {old with store:=NativeColdIntervals.isolate old.store (scope P extents r)}

def initial : Banks P :=
  let extents := NativeBranchPieceAccess.region P
  (rows P).foldl (divide P extents) (mounted P)

theorem preserved (banks : Banks P) (r : Packet P) (a : Piece P) :
    ((divide P (NativeBranchPieceAccess.region P) banks r).read a).store.machine=(banks.read a).store.machine := by
  unfold divide
  by_cases same : r.1=a
  · subst a;rw [written]
    let area := scope P (NativeBranchPieceAccess.region P) r
    let old := (banks.read r.1).store
    change (NativeColdIntervals.isolate old area).machine=old.machine
    cases cut : NativeSplitBlocks.next area.last <;> simp [NativeColdIntervals.isolate,cut,NativeColdOffers.partition]
  · rw [other _ _ _ _ same]

theorem machine (a : Piece P) : ((initial P).read a).store.machine=((mounted P).read a).store.machine := by
  have fold (rs : List (Packet P)) (b : Banks P) :
      ((rs.foldl (divide P (NativeBranchPieceAccess.region P)) b).read a).store.machine=(b.read a).store.machine := by
    induction rs generalizing b with
    | nil => rfl
    | cons r rs ih => exact (ih _).trans (preserved P b r a)
  exact fold _ _

def offer : NativeOrdinaryMailbox.Deposit P→Banks P→Banks P :=
  let owners := (NativeBareComponents.partition P.edges (NativeBranchPieces.flags P)).2.owner
  let handles := NativeOrdinaryOnlineService.direct (NativeBranchPieceAccess.handles P)
  fun d banks =>
    let a := owners.get d.head
    let updated := NativeOrdinaryService.offer (handles a) (banks.read a) ⟨d.head,d.price,0⟩
    banks.write a updated

theorem decreased (d : NativeOrdinaryMailbox.Deposit P) (banks : Banks P) :
    (offer P d banks).read (piece P d.head)=
      NativeOrdinaryService.offer (NativeBranchPieceAccess.handles P (piece P d.head)) (banks.read (piece P d.head)) ⟨d.head,d.price,0⟩ := by
  unfold offer
  rw [written,NativeOrdinaryOnlineService.direct_at]

theorem apart (d : NativeOrdinaryMailbox.Deposit P) (banks : Banks P) (a : Piece P) (diff : piece P d.head≠a) :
    (offer P d banks).read a=banks.read a := other _ _ _ _ diff

end UndirectedSSSP.NativeOrdinaryWorldBanks
