import NativeAtomActiveBlock
import NativeAtomRoot
import NativeAtomAssembly
import NativeAtomHosts
import NativeLargeSubatomGraph

/-! Compact the selected center/stub component of the actual graft snapshot.
All planning links keep their original ordinals, including zero shoulders
and repeated or parallel short operations. -/

noncomputable section
namespace UndirectedSSSP.NativeAtomServiceGraph
open scoped NNReal
open NativeAtomSnapshot (Raw)
open NativeAtomPorts (Atom)
open NativeLocalCenters (Point Link center stub number)
open NativeRoles (Address)
open NativeMergeHierarchy (Tree)
open NativeClockGaps (Anchors Leg)
open NativeSelectedPaths (graph)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open Bottleneck (Path)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
    {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}
set_option quotPrecheck false
set_option maxHeartbeats 300000
variable (c : Raw one ε cap a)
local notation "t" => NativeAtomRoot.tree c

def block := NativeAtomActiveBlock.build c.active a.anchor
local notation "b" => block c

theorem port_mem (i : Fin q) : number (c.point i)∈(t).leaves :=
  NativeAtomRoot.name c i ▸ (t).name_mem NativeBaseCuts.mark (NativeAtomRoot.site c i)

theorem stub_mem (i : Fin q) : number (stub i)∈(t).leaves := by
  have same : (c.places.get (number (stub i))).tree=c.root := by
    rcases c with ⟨_,rfl,_,rfl,_,rfl,_,rfl,_,rfl⟩
    exact a.stub_root one ε cap i
  obtain ⟨r,u,read,loc,label,place⟩ := NativeAtomRoot.named c (number (stub i))
  have root : r=NativeAtomRoot.id c := Fin.ext ((congrArg OrderedCuts.Location.tree place).symm.trans same)
  subst r
  obtain rfl : u=t := Option.some.inj (read.symm.trans (NativeAtomRoot.stored c))
  exact label ▸ (t).name_mem NativeBaseCuts.mark loc

theorem active_mem (i : Fin q) (on_ : i∈NativeCenterWords.active c.short) : number (center i)∈(t).leaves := by
  have yes := (NativeCenterWords.activeMask_exact c.short i).mpr ((NativeCenterWords.active_exact _ _).mp on_)
  rw [←c.active_exact] at yes
  simpa only [Raw.point,yes,ite_true] using port_mem c i

theorem endpoints (e : Link g ports K) (listed : e∈c.links) :
    number e.tail∈(t).leaves ∧ number e.head∈(t).leaves := by
  rw [c.links_exact] at listed
  rcases List.mem_append.mp listed with first|stubs
  · rcases List.mem_append.mp first with rows|shoulders
    · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp rows
      exact ⟨active_mem c _ ((NativeCenterWords.active_exact _ _).mpr ⟨d,mem,.inl rfl⟩),
        active_mem c _ ((NativeCenterWords.active_exact _ _).mpr ⟨d,mem,.inr rfl⟩)⟩
    · obtain ⟨i,on_,rfl⟩ := List.mem_map.mp shoulders
      exact ⟨active_mem c _ on_,stub_mem c _⟩
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp stubs
    exact ⟨stub_mem c _,stub_mem c _⟩

/-- The cheap preplacement inventory agrees as a set with the selected
positive component. Its numbering requires only the bitmap. -/
theorem names (x : Fin (q+q)) : x∈(b).names.toList ↔ x∈(t).leaves := by
  rw [show (b).names.toList=NativeAtomActiveBlock.members c.active from NativeAtomActiveBlock.named ..]
  let v := NativeLocalCenters.decode x
  have decode : number v=x := finSumFinEquiv.apply_symm_apply x
  rw [←decode,NativeAtomActiveBlock.occurs]
  constructor
  · intro flag
    cases eqv : v with
    | inr i => exact stub_mem c i
    | inl i =>
      rw [eqv] at flag
      exact active_mem c i ((NativeCenterWords.active_exact _ _).mpr
        ((NativeCenterWords.activeMask_exact c.short i).mp (c.active_exact ▸ flag)))
  · intro inside
    let seed := number (stub a.anchor)
    have bits {u} : u∈c.links → NativeCenterMask.flag c.active u.tail=true ∧ NativeCenterMask.flag c.active u.head=true := by
      intro h
      rw [c.links_exact] at h
      rcases List.mem_append.mp h with initial|defines
      · rcases List.mem_append.mp initial with shorts|wings
        · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp shorts
          rw [c.active_exact]
          exact ⟨(NativeCenterWords.activeMask_exact c.short _).mpr ⟨d,mem,.inl rfl⟩,
            (NativeCenterWords.activeMask_exact c.short _).mpr ⟨d,mem,.inr rfl⟩⟩
        · obtain ⟨i,on_,rfl⟩ := List.mem_map.mp wings
          rw [c.active_exact]
          exact ⟨(NativeCenterWords.activeMask_exact c.short i).mpr ((NativeCenterWords.active_exact _ _).mp on_),rfl⟩
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp defines
        exact ⟨rfl,rfl⟩
    have usable (u y : Fin (q+q)) (link : NativeDefiningAtoms.Arc t u y) :
        NativeAtomActiveBlock.enabled c.active u=true := by
      obtain ⟨e,mem,orientation⟩ := link
      obtain ⟨idx,left,right,_⟩ := NativeLocalSelected.stored c (NativeAtomRoot.stored c) mem
      have flags := bits (List.get_mem c.links ⟨e.id,idx⟩)
      rcases orientation with ⟨start,_⟩|⟨_,start⟩
      · simpa only [start.symm,left,NativeAtomActiveBlock.enabled,NativeLocalCenters.decode_number,List.get_eq_getElem] using flags.1
      · simpa only [start.symm,right,NativeAtomActiveBlock.enabled,NativeLocalCenters.decode_number,List.get_eq_getElem] using flags.2
    have first (u y : Fin (q+q)) (route : Path (NativeDefiningAtoms.Arc t) u y) :
        u=y ∨ NativeAtomActiveBlock.enabled c.active u=true := by
      cases route with
      | nil => exact .inl rfl
      | cons edge _ => exact .inr (usable _ _ edge)
    rcases first _ _ (NativeDefiningAtoms.connected t (NativeAtomRoot.joined c) inside (stub_mem c a.anchor)) with eq|ok
    · have same := finSumFinEquiv.injective eq
      exact same ▸ rfl
    · simpa only [NativeAtomActiveBlock.enabled,NativeLocalCenters.decode_number] using ok

def entrance (i : Fin q) := (b).index (number (c.point i))

theorem entrance_name (i : Fin q) : (b).names.get (entrance c i)=number (c.point i) :=
  (b).lookup _ ((names c _).mpr (port_mem c i))

def rows : Vector (Link g ports K) c.links.length := ⟨c.links.toArray,List.size_toArray⟩
local notation "row" => (rows c).get

def localGraph (rate : ℝ≥0) : Edges (b).size c.links.length :=
  let roster := b
  (rows c).map fun e => ⟨roster.index (number e.tail),roster.index (number e.head),rate*e.cost⟩

theorem read (rate : ℝ≥0) (i : Fin c.links.length) : (localGraph c rate).get i=
    ⟨(b).index (number (row i).tail),(b).index (number (row i).head),rate*(row i).cost⟩ := Vector.getElem_map _ _

theorem original (rate : ℝ≥0) (i : Fin c.links.length) :
    (b).names.get ((localGraph c rate).get i).left=number (row i).tail ∧
    (b).names.get ((localGraph c rate).get i).right=number (row i).head ∧
    ((localGraph c rate).get i).weight=rate*(row i).cost := by
  have h := endpoints c (row i) (List.get_mem c.links i)
  rw [read]
  exact ⟨(b).lookup _ ((names c _).mpr h.1),(b).lookup _ ((names c _).mpr h.2),rfl⟩

def points (phase : Fin q→ℝ) : Anchors (Fin (b).size) (Fin n) :=
  let src := NativeCenterLegs.points g ports phase
  ⟨src.site ∘ (b).names.get,src.offset ∘ (b).names.get⟩

theorem entrance_phase (phase : Fin q→ℝ) (i : Fin q) : (points c phase).offset (entrance c i)=phase i := by
  change (NativeCenterLegs.points g ports phase).offset ((b).names.get _)=_
  rw [entrance_name]
  exact (NativeAtomHosts.phase c phase i).symm

def enter (phase : Fin q→ℝ) (i : Fin q) : NativeClockGaps.Route (graph es)
    ((NativeAtomHosts.hosts g ports phase).site i) ((points c phase).site (entrance c i)) (NativeAtomHosts.radius c i) := by
  change NativeClockGaps.Route _ _ ((NativeCenterLegs.points g ports phase).site ((b).names.get _)) _
  rw [entrance_name]
  exact NativeAtomHosts.enter c phase i

theorem order_size : (b).size≤q+q := (NativeAtomActiveBlock.work c.active a.anchor).2.2

theorem row_size : c.links.length≤a.rows.length+q+a.stubs.length := by
  rw [c.links_exact,c.short_exact]
  exact NativeCenterWords.plan_size ..

private theorem inside (x : Fin (b).size) : (b).names.get x∈(t).leaves := by
  apply (names c _).mp
  rw [NativeAtomBlock.get_list]
  exact List.getElem_mem _

private theorem edge (rate : ℝ≥0) {x y} (arc : NativeDefiningAtoms.Arc t x y) :
    ∃ i,LocalArms.Uses (localGraph c rate) ((b).index x) i ((b).index y) := by
  obtain ⟨e,used,dir⟩ := arc
  obtain ⟨idx,tail,head,_⟩ := NativeLocalSelected.stored c (NativeAtomRoot.stored c) used
  let i : Fin c.links.length := ⟨e.id,idx⟩
  have src : e.tail=number (row i).tail := tail
  have dst : e.head=number (row i).head := head
  refine ⟨i,_,rfl,rfl,?_⟩
  rw [read]
  rcases dir with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨congrArg (b).index (src.symm.trans l),congrArg (b).index (dst.symm.trans r)⟩
  · exact .inr ⟨congrArg (b).index (src.symm.trans l),congrArg (b).index (dst.symm.trans r)⟩

theorem paths (rate : ℝ≥0) (x y : Fin (b).size) :
    Path (fun u v => ∃i,LocalArms.Uses (localGraph c rate) u i v) x y := by
  have map {x y} (p : Path (NativeDefiningAtoms.Arc t) x y) :
      Path (fun u v => ∃i,LocalArms.Uses (localGraph c rate) u i v) ((b).index x) ((b).index y) := by
    induction p with
    | nil => exact .nil _
    | cons a _ ih => exact .cons (edge c rate a) ih
  have route := map (NativeDefiningAtoms.connected t (NativeAtomRoot.joined c) (inside c x) (inside c y))
  rw [NativeAtomBlock.Block.index_name,NativeAtomBlock.Block.index_name] at route
  exact route

theorem connected (rate : ℝ≥0) : Connected (OriginalLocal.tagged (localGraph c rate)) := by
  intro cut nonempty proper
  obtain ⟨x,first⟩ := nonempty
  obtain ⟨y,last⟩ : ∃y,y∉cut := by
    by_contra! all
    exact proper (Finset.eq_univ_iff_forall.mpr all)
  have route := paths c rate x y
  obtain ⟨u,v,yes,no,i,⟨e,hit,_,dir⟩⟩ := Kruskal.path_crosses (s:=fun i => decide (i∈cut)) route (by simp [first]) (by simp [last])
  obtain rfl := Option.some.inj hit
  rcases dir with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨(i,false),?_,?_⟩
    · change ((localGraph c rate).get i).left∈cut; rw [l]; exact of_decide_eq_true yes
    · change ((localGraph c rate).get i).right∉cut; rw [r]; exact of_decide_eq_false no
  · refine ⟨(i,true),?_,?_⟩
    · change ((localGraph c rate).get i).right∈cut; rw [r]; exact of_decide_eq_true yes
    · change ((localGraph c rate).get i).left∉cut; rw [l]; exact of_decide_eq_false no

end UndirectedSSSP.NativeAtomServiceGraph
