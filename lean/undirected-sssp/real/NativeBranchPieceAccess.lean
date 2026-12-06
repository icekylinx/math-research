import NativeBranchPieceChildren
import NativeColdPivot

/-! Dispatch shares one direct-address table and one monotone Euler tape
per physical piece. A flat root's sentinel lies at the last entry, so its
RMQ against a physical leaf returns the child's stored local ordinal. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieceAccess
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchPieces (Piece piece)
open NativeBranchPieceBanks (contents indices)
open NativeBranchDispatch (atom representative)
open NativeColdDirectory (Entry Index depth at_)
open NativeColdIntervals (Range)
open Accounting (bits)
variable {n m h : Nat} (P : Input n m h)

def height (a : Piece P) := bits (NativeBranchPieceBanks.length P a)

def handles : (a : Piece P) → NativeColdOffers.Handles (Fin n) (height P a) :=
  let ranks := indices P
  let layout := contents P
  fun a =>
    let data := (layout.get a).toArray
    let names := Vector.ofFn (fun i : Fin (2^height P a) => data[i.val]?)
    ⟨names,fun x => NativeSplitRuns.handle (ranks a x),by
      intro i x eq
      have read : names.get i=data[i.val]? := Vector.getElem_ofFn i.isLt
      rw [read] at eq
      have live : i.val<(layout.get a).length := by
        by_contra! far
        have out : data.size≤i.val := by simpa [data] using far
        rw [getElem?_neg data i.val (by omega : ¬ i.val<data.size)] at eq
        contradiction
      let localId : Fin (NativeBranchPieceBanks.length P a) := ⟨i.val,live⟩
      have atLeaf : (layout.get a).get localId=x := by
        rw [getElem?_pos data i.val (by simpa [data] using live),Option.some.injEq] at eq
        exact eq
      have recovery := NativeBranchPieceBanks.index_read P a localId
      change indices P a ((layout.get a).get localId)=localId at recovery
      rw [atLeaf] at recovery
      apply Fin.ext
      exact congrArg (fun t : Fin (NativeBranchPieceBanks.length P a) => t.val) recovery⟩

def tape (labels : Array Nat) := labels.zipIdx.map (fun p => ((some p.1,(p.2:Int)) : Entry Nat))
def prepare (labels : Array Nat) : Index Nat :=
  let v := tape labels
  ⟨v,EulerRMQ.build (depth v) v.size (RMQSize.size v.size)⟩

theorem at_entry (labels : Array Nat) (i : Nat) (live : i<labels.size) :
    at_ (tape labels) i=(some labels[i],(i:Int)) := by
  simp [at_,tape,live]

theorem access (labels : Array Nat) (i : Nat) (live : i<labels.size) :
    NativeColdDirectory.lookup (prepare labels) i (labels.size-1)=some labels[i] := by
  let v := tape labels
  have sz : v.size=labels.size := by simp [v,tape]
  have named (j : Nat) (hj : j<v.size) : depth v j=(j:Int) := congrArg Prod.snd (at_entry labels j (sz ▸ hj))
  have unit : SignBlocks.UnitSteps (depth v) v.size := fun j hj => .inl (by rw [named _ hj,named j (by omega)];simp)
  let j := EulerRMQ.query (depth v) (prepare labels).ranges i (labels.size-1)
  have lim : i≤labels.size-1 := by omega
  have selected : RangeMin.Attains (depth v) i (labels.size-1+1) j :=
    EulerRMQ.correct _ _ _ _ _ unit (RMQSize.small _).1 lim (by change labels.size-1<v.size;omega)
  have minimal := selected.2.2 i le_rfl (by omega)
  rw [named j (by have := selected.2.1;omega),named i (by omega)] at minimal
  have eq : j=i := by have := selected.1;omega
  change (at_ v (EulerRMQ.query (depth v) _ (min i _) (max i _))).1=_
  rw [min_eq_left lim,max_eq_right lim]
  change (at_ v j).1=_
  rw [eq,at_entry labels i live]

def rosters := let ps := rows P
  (⟨(ps.map (fun r => r.2.sites)).toArray,by simp⟩ : Vector (List (Fin n)) ps.length)

def ordinals := NativeGroupedSlots.slots (rosters P)

theorem present (k : Fin (rows P).length) : (rosters P).get k=((rows P).get k).2.sites := by
  simp [rosters,Vector.get,Fin.cast]

theorem order (r : Packet P) (seen : r∈rows P) : r.2.sites.Nodup := by
  rw [NativeBranchPieceCalendars.ordering P seen]
  apply List.Nodup.filter
  apply List.Nodup.filter
  rw [NativeBranchPieceBanks.preorder]
  exact AutomaticMarkedMST.vertex_unique (NativeSmallBranchInput.rooted P).valid

theorem ordinal (k : Fin (rows P).length) (i : Fin ((rosters P).get k).length) :
    (ordinals P).get (((rosters P).get k).get i)=i.val := by
  apply NativeGroupedSlots.read
  · intro j
    rw [present]
    exact order P _ (List.get_mem ..)
  · intro a b x la lb
    rw [present] at la lb
    have left := (NativeBranchPieceCalendars.members P (List.get_mem (rows P) a) x).mp la
    have right := (NativeBranchPieceCalendars.members P (List.get_mem (rows P) b) x).mp lb
    have eq := left.2.1.symm.trans right.2.1
    apply Fin.ext
    apply (NativeBranchPieceEvents.unique P).eq_of_getElem_eq (i:=a.val) (j:=b.val) (by simp) (by simp)
    simpa using eq

def labels :=
  let id := ordinals P
  let own := (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).2
  (contents P).map (fun xs => (xs.map (fun x => id.get (own.roots.get (own.owner.get x)))).toArray)

def common :=
  let all := labels P
  Vector.ofFn (fun a : Piece P =>
    let tags := all.get a
    (prepare tags, Array.range (2^height P a),tags.size-1))

def region : (a : Piece P) → Fin n → Range (height P a) :=
  let ranks := indices P
  let own := (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).2.owner
  let members := NativeBareComponents.groups P.edges (NativeBranchDispatch.flags P)
  fun a x =>
    let pos := ranks a
    let cluster := members.get (own.get x)
    let l := NativeSplitRuns.handle (pos (cluster.headD x))
    let r := NativeSplitRuns.handle (pos (cluster.getLastD x))
    ⟨min l r,max l r,min_le_max⟩

def directory : (r : Packet P) → NativeColdPivot.Directory (height P r.1) r.2.tail.length :=
  let shared := common P
  let extents := region P
  fun r =>
    let shard := shared.get r.1
    ⟨shard.1,⟨shard.2.1,by
      have eq : shard.2.1=Array.range (2^height P r.1) := congrArg (fun q : Index Nat × Array Nat × Nat => q.2.1) (Vector.getElem_ofFn (f:=fun a : Piece P => (prepare ((labels P).get a),Array.range (2^height P a),((labels P).get a).size-1)) r.1.isLt)
      simp [eq]⟩,shard.2.2,(NativeBranchPieceChildren.anchors P r).map (extents r.1)⟩

/-- A named entrance returns the ordinal of its actual atom in this
piece-width packet. The directory may be queried at any vertex of that atom. -/
theorem resolve (k : Fin (rows P).length) (i : Fin ((rows P).get k).2.sites.length)
    (x : Fin n) (same : atom P x=atom P (((rows P).get k).2.sites.get i)) :
    let r := (rows P).get k
    let pos := NativeSplitRuns.handle (indices P r.1 x)
    NativeColdPivot.child (directory P r) pos=some ⟨i.val,i.isLt⟩ := by
  let r := (rows P).get k
  let rep := r.2.sites.get i
  let a := r.1
  let pos := indices P a x
  let tags := (labels P).get a
  have known : r∈rows P := List.get_mem _ _
  have member := (NativeBranchPieceCalendars.members P known rep).mp (List.get_mem r.2.sites i)
  have owner : piece P x=a := (NativeBranchPieces.atomic P same).trans (congrArg Prod.fst member.2.1)
  have site : ((contents P).get a).get pos=x := by
    change ((contents P).get a).get (indices P a x)=x
    rw [←owner]
    exact NativeBranchPieceBanks.address P x
  have rank : (ordinals P).get rep=i.val := by
    have view := present P k
    let v : Fin ((rosters P).get k).length := ⟨i.val,by rw [view];exact i.isLt⟩
    have eq : ((rosters P).get k).get v=rep := getElem_congr_coll (i:=i.val) (w:=v.isLt) view
    exact eq ▸ ordinal P k v
  have id : representative P (atom P x)=rep := (congrArg (representative P) same).trans member.1
  have batch : tags=(((contents P).get a).map (fun t => (ordinals P).get (representative P (atom P t)))).toArray := Vector.getElem_map _ a.isLt
  have size : tags.size=NativeBranchPieceBanks.length P a := by rw [batch];simp
  have live : pos.val<tags.size := by rw [size];exact pos.isLt
  have mapping : tags[pos.val]=i.val := by
    simp only [batch,List.getElem_toArray,List.getElem_map]
    change (ordinals P).get (representative P (atom P (((contents P).get a).get pos)))=i.val
    rw [site,id,rank]
  have shard : (common P).get a=(prepare tags,Array.range (2^height P a),tags.size-1) := Vector.getElem_ofFn a.isLt
  have index : (directory P r).index=prepare tags := congrArg (fun q : Index Nat × Array Nat × Nat => q.1) shard
  have end_ : (directory P r).sentinel=tags.size-1 := congrArg (fun q : Index Nat × Array Nat × Nat => q.2.2) shard
  have offsets : (directory P r).leafOffset.toArray=Array.range (2^height P a) := congrArg (fun q : Index Nat × Array Nat × Nat => q.2.1) shard
  have offset : (directory P r).leafOffset.get (NativeSplitRuns.handle pos)=pos.val := by
    have bound : pos.val<(directory P r).leafOffset.toArray.size := by rw [offsets,Array.size_range];exact (NativeSplitRuns.handle pos).isLt
    change (directory P r).leafOffset.toArray[pos.val]'bound=pos.val
    simp [offsets]
  change NativeColdPivot.child (directory P r) (NativeSplitRuns.handle pos)=_
  unfold NativeColdPivot.child
  rw [index,end_,offset,access tags _ live,mapping]
  simp [show i.val<r.2.tail.length+1 from i.isLt]

end UndirectedSSSP.NativeBranchPieceAccess
