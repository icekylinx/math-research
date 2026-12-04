import NativeSubatomDonorSlots
import NativeSubatomPhysicalEdges

/-! Share the true indexed cutoff of a gate or corridor with every
shadow arm it subsidizes. A shadow edge reads a donor bucket in
constant time after the input price lookups have been materialized. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomOutsideBuckets
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomDonorSlots (Bucket Registered Fits gateTable corridorTable)
open NativeSubatomMergeEdges (Event Origin)
open NativeSubatomShadowLinks (gates corridors inherited seeds)
open ReferenceShadows (Demand)
open ReferenceGateWindows (GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false

def donors :=
  let states := gateTable es conn s j
  let rows := corridorTable es conn s j
  fun i : Nat => if a : i<4*n then states.get ⟨i,a⟩ else if b : i-4*n<m then rows.get ⟨i-4*n,b⟩ else none

theorem state (x : Fin (4*n)) : donors es conn s j x.val=(gateTable es conn s j).get x := dite_eq_left x.isLt

theorem edge (i : Fin m) : donors es conn s j (4*n+i.val)=(corridorTable es conn s j).get i := by
  let id := 4*n+i.val
  have large : ¬id<4*n := by dsimp [id];omega
  have eq : id-4*n=i.val := by dsimp [id];omega
  simp [donors,large,eq,i.isLt,id]

theorem origin (d : Demand n) (mem : d∈seeds es conn s j) : Registered es conn s j (donors es conn s j d.id) d.price := by
  rcases List.mem_append.mp mem with gate|corr
  · obtain ⟨row,inside,rfl⟩ := List.mem_map.mp gate
    rw [show row.demand.id=row.state.val from rfl,state]
    exact NativeSubatomDonorSlots.gate es conn s j _ _ ((ReferenceShadows.gate_link_iff _ _ row).mp inside).2
  · obtain ⟨row,inCorr,sent⟩ := List.mem_flatMap.mp corr
    obtain ⟨i,present,rfl⟩ := List.mem_map.mp inCorr
    simp only [ReferenceShadows.CorridorLink.demands,List.mem_cons,List.not_mem_nil,or_false] at sent
    rcases sent with rfl|rfl <;>
      simpa only [edge] using NativeSubatomDonorSlots.corridor es conn s j i present

def rows : List (Event es conn s j) :=
  (gates es conn s j).map NativeSubatomMergeEdges.gate ++ (corridors es conn s).map NativeSubatomMergeEdges.corridor ++
  (inherited es conn s j).map NativeSubatomMergeEdges.arm

def sponsor : Origin n m k→Nat
  | .inside _ => 0
  | .state x => x.val
  | .corridor i => 4*n+i.val
  | .arm _ d => d

theorem registered (r : Event es conn s j) (mem : r∈rows es conn s j) :
    Registered es conn s j (donors es conn s j (sponsor r.id)) r.height := by
  simp only [rows,List.mem_append,List.mem_map] at mem
  rcases mem with ((⟨g,ok,rfl⟩|⟨c,ok,rfl⟩)|⟨a,ok,rfl⟩)
  · exact origin es conn s j g.demand (List.mem_append_left _ (List.mem_map.mpr ⟨g,ok,rfl⟩))
  · obtain ⟨i,present,rfl⟩ := List.mem_map.mp ok
    exact edge es conn s j i ▸ NativeSubatomDonorSlots.corridor es conn s j i present
  · obtain ⟨_,_,d,inD,_,had⟩ := NativeSubatomShadowLinks.physical es conn s j ok
    change Registered es conn s j (donors es conn s j (ofLex a.stamp).2) (ofLex a.stamp).1
    rw [←had]
    exact origin es conn s j d inD

def inventory :=
  let lookup := donors es conn s j
  (rows es conn s j).map (fun r => (r,((lookup (sponsor r.id)).map Bucket.key).getD 0))

theorem exact (r : Event es conn s j) (t : Nat) (mem : (r,t)∈inventory es conn s j) :
    r∈rows es conn s j ∧ ((r.height=0 ∧ t=0) ∨
      ∃k,t=k+1 ∧ GlobalPred (NativeSubatomBandGrid.grid es conn s j) k r.height ∧
        r.height<2*(NativeSubatomBandGrid.grid es conn s j).value k) := by
  obtain ⟨a,inA,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,ord⟩ := Prod.mk.inj eq
  obtain ⟨b,rd,pays,_⟩ := registered es conn s j a inA
  change ((donors es conn s j (sponsor a.id)).map Bucket.key).getD 0=t at ord
  rw [rd] at ord
  exact ⟨inA,ord ▸ pays⟩

theorem count : (inventory es conn s j).length≤5*n+1+2*(n/NativeLocalPivots.limit n) := by
  simpa [inventory,rows,Nat.add_assoc] using NativeSubatomShadowLinks.count es conn s j

end UndirectedSSSP.NativeSubatomOutsideBuckets
