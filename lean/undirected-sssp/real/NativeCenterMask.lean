import NativeAtomPorts
import ExecutableFrontend

/-! Select the anchor's genuine planning component directly from the
active-center mask. Every stub is attached by the old defining tree;
every active center has a private shoulder, and each actual planning
row has two included endpoints. This avoids building or sorting a
local hierarchy before the positive-graph reduction. -/
noncomputable section
namespace UndirectedSSSP.NativeCenterMask
open scoped NNReal
open OriginalOutput (OriginalWalk Reachable Incident)
open ExecutableFrontend (SourceMask inputGraph)
open NativeLocalCenters (Point center stub number decode Link Occurrence Defining edges)
open NativeRoles (Address)
open NativeAtomPorts (Atom StubArc)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {ports : Fin q → Address n} {K factor : ℝ≥0}
variable (one : 1≤K) (ε cap : ℝ≥0) (a : Atom g ports K factor)
set_option quotPrecheck false
local notation "S" => a.shortRows ε cap
local notation "P" => a.plan one ε cap
local notation "E" => edges (ε/5) P
local notation "source" => number (stub a.anchor)

def flag (bits : Vector Bool q) : Point q → Bool
  | .inl i => bits.get i
  | .inr _ => true

def bitmap :=
  let actual := NativeCenterWords.activeMask (S)
  Vector.ofFn (fun i : Fin (q+q) => flag actual (decode i))

theorem bit (v : Point q) : (bitmap ε cap a).get (number v)=flag (NativeCenterWords.activeMask (S)) v := by
  have read : (bitmap ε cap a).get (number v)=flag (NativeCenterWords.activeMask (S)) (decode (number v)) := Vector.getElem_ofFn _
  rw [read,NativeLocalCenters.decode_number]

private theorem endpoints (e : Link g ports K) (member : e∈P) :
    (bitmap ε cap a).get (number e.tail)=true ∧ (bitmap ε cap a).get (number e.head)=true := by
  rw [bit,bit]
  rcases List.mem_append.mp member with first | inherited
  · rcases List.mem_append.mp first with short | shoulder
    · obtain ⟨row,present,rfl⟩ := List.mem_map.mp short
      exact ⟨(NativeCenterWords.activeMask_exact (S) row.fromPort).mpr ⟨row,present,.inl rfl⟩,
        (NativeCenterWords.activeMask_exact (S) row.toPort).mpr ⟨row,present,.inr rfl⟩⟩
    · obtain ⟨i,has,rfl⟩ := List.mem_map.mp shoulder
      exact ⟨(NativeCenterWords.activeMask_exact (S) i).mpr ((NativeCenterWords.active_exact (S) i).mp has),rfl⟩
  · obtain ⟨defining,_,rfl⟩ := List.mem_map.mp inherited
    exact ⟨rfl,rfl⟩

private theorem from_row (e : Link g ports K) (mem : e∈P) : Reachable (inputGraph (E)) (number e.tail) (number e.head) := by
  obtain ⟨i,valid,atI⟩ := List.mem_iff_getElem.mp mem
  have read : (E).get ⟨i,valid⟩=e.edge (ε/5) := (NativeLocalCenters.edges_get ..).trans (congrArg (NativeLocalCenters.Link.edge (ε/5)) atI)
  have arc : Incident (inputGraph (E)) ⟨i,valid⟩ (number e.tail) ((ε/5)*e.cost) (number e.head) := ⟨_,rfl,by rw [read]; rfl,.inl ⟨by rw [read]; rfl,by rw [read]; rfl⟩⟩
  exact ⟨_,.snoc .nil arc trivial⟩

private theorem join {u v z : Fin (q+q)} (onePath : Reachable (inputGraph (E)) u v) (rest : Reachable (inputGraph (E)) v z) :
    Reachable (inputGraph (E)) u z := by
  obtain ⟨l,p⟩ := onePath; obtain ⟨r,t⟩ := rest; exact ⟨_,p.append t⟩

private theorem back {x y : Fin (q+q)} (path : Reachable (inputGraph (E)) x y) : Reachable (inputGraph (E)) y x :=
  let ⟨l,w⟩ := path; ⟨l,ZeroContraction.reverse_walk w⟩

theorem stubs (i : Fin q) : Reachable (inputGraph (E)) source (number (stub i)) := by
  have walk {u v : Fin q} (path : Bottleneck.Path (StubArc a.stubs) u v) : Reachable (inputGraph (E)) (number (stub u)) (number (stub v)) := by
    induction path with
    | nil => exact ⟨0,.nil⟩
    | @cons u w v edge _ ih =>
      obtain ⟨d,actual,way⟩ := edge
      have hit := from_row one ε cap a d.link (List.mem_append_right _ (List.mem_map.mpr ⟨d,actual,rfl⟩))
      rcases way with ⟨l,r⟩|⟨l,r⟩
      · exact join one ε cap a (by simpa only [NativeLocalCenters.Defining.link,l,r] using hit) ih
      · exact join one ε cap a (back one ε cap a (by simpa only [NativeLocalCenters.Defining.link,l,r] using hit)) ih
  exact walk (a.spanning i)

theorem centers {i : Fin q} (active : (NativeCenterWords.activeMask (S)).get i=true) :
    Reachable (inputGraph (E)) source (number (center i)) := by
  have mark : i∈NativeCenterWords.active (S) := (NativeCenterWords.active_exact (S) i).mpr ((NativeCenterWords.activeMask_exact (S) i).mp active)
  have hit := from_row one ε cap a (NativeLocalCenters.shoulder one i) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,mark,rfl⟩)))
  exact join one ε cap a (stubs one ε cap a i) (back one ε cap a hit)

theorem connected (x : Fin (q+q)) : (bitmap ε cap a).get x=true ↔ Reachable (inputGraph (E)) source x := by
  constructor
  · let v := decode x
    have eq : number v=x := finSumFinEquiv.apply_symm_apply x
    rw [←eq,bit]
    cases v with
    | inl i => exact centers one ε cap a
    | inr i => exact fun _ => stubs one ε cap a i
  · rintro ⟨l,path⟩
    cases path with
    | nil => rw [bit]; rfl
    | @snoc u y w cost i pre edge _ =>
      obtain ⟨row,read,_,dir⟩ := edge
      obtain rfl := Option.some.inj read
      have keep := endpoints one ε cap a ((P).get i) (List.get_mem ..)
      rw [NativeLocalCenters.edges_get] at dir
      rcases dir with ⟨_,e⟩|⟨e,_⟩
      · exact e ▸ keep.2
      · exact e ▸ keep.1

def mask : SourceMask (E) source := ⟨bitmap ε cap a,connected one ε cap a⟩

theorem entered (i : Fin q) : (mask one ε cap a).active (number (a.point ε cap i)) := by
  change (bitmap ε cap a).get (number (a.point ε cap i))=true
  rw [bit]; unfold Atom.point; split <;> rename_i test
  · exact test
  · rfl

end UndirectedSSSP.NativeCenterMask
