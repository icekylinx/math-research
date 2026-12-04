import NativeRoundedWide

/-! The wide shell pass works on the compact list of positive short price
components. Every positive physical site has a directly readable component
name and an exact integer octave relative to that component's base. -/
noncomputable section
namespace UndirectedSSSP.NativeBroadSites
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeNearComponents (Block block)
open NativeRoundedWide (W)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "I" => NativeShortMesh.mesh q
local notation "addr" => NativeShortCodes.address q
local notation "P" => NativeRoundedWide.padding N

def live : List (Block (I)) :=
  let roots := NativeShellDiscovery.roots (I)
  let price := (I).radius
  (List.finRange _).filter (fun c => decide (0<price.get (roots.get c)))
def packed := NativePaidSlots.pack (live q)
abbrev Class := Fin (packed q).size
abbrev short (c : Class q) := (packed q).roots.get c

private theorem listed (c : Block (I)) : c∈live q ↔ NativePaddedGrids.Active (I) c := by
  simp only [live,List.mem_filter,FiniteMetric.member_range,true_and,decide_eq_true_eq,NativeShellDiscovery.root_read]

theorem count : (packed q).size≤(NativePaddedGrids.positives (I)).card := by
  have same : (live q).toFinset=NativePaddedGrids.positives (I) := by
    ext c; simp only [List.mem_toFinset,listed,NativePaddedGrids.positives,Finset.mem_filter,Finset.mem_univ,true_and]
  have unique : (live q).Nodup := (List.nodup_finRange _).filter _
  rw [←same,List.toFinset_card_of_nodup unique]
  exact NativePaidSlots.size _

def codes :=
  let owner := (NativeNearComponents.parts (I)).2.owner
  let inverse := (packed q).owner
  Vector.ofFn (fun x : Fin N => inverse.get (owner.get (addr (.wide x))))

def ranks :=
  let order := NativePaddedGrids.positions (I) P
  Vector.ofFn (fun x : Fin N => (order.get (addr (.wide x))).1)

abbrev base (c : Class q) := NativeNearTables.base (I) (short q c)
def span (c : Class q) := 2*((NativeNearComponents.groups (I)).get (short q c)).length*(I).exponent

theorem packed_at {x : Fin N} (positive : 0<W q x) :
    ∃c,(codes q).get x=some c ∧ short q c=block (I) (addr (.wide x)) := by
  have pen := positive.trans_le (NativeRoundedWide.bracket q x).1
  have fit := NativeShortMesh.envelope_at q x pen
  have stock := NativePaddedGrids.active (I) (addr (.wide x)) (pen.trans_eq fit.symm)
  obtain ⟨c,read,same⟩ := NativePaidSlots.present (live q) ((listed q _).mpr stock)
  exact ⟨c,(Vector.getElem_ofFn _).trans read,same⟩

theorem rooted {x : Fin N} {c : Class q} (positive : 0<W q x) (here : (codes q).get x=some c) :
    (ranks q).get x≤span q c ∧ W q x=base q c*2^(ranks q).get x := by
  let a := addr (.wide x)
  let i := ((NativePaddedGrids.positions (I) P).get a).1
  obtain ⟨c',read,source⟩ := packed_at q positive
  obtain rfl := Option.some.inj (read.symm.trans here)
  have pen := positive.trans_le (NativeRoundedWide.bracket q x).1
  have old := NativeShortMesh.envelope_at q x pen
  have live : 0<NativeNearComponents.r (I) a := pen.trans_eq old.symm
  have bound := (NativePaddedGrids.position_at (I) P (NativeShortMesh.positive_exponent q) live).1
  have active := NativePaddedGrids.active (I) a live
  change i+P≤NativePaddedGrids.width (I) P (block (I) a) at bound
  rw [NativePaddedGrids.width,ite_eq_left active] at bound
  have recorded : (ranks q).get x=i := Vector.getElem_ofFn _
  rw [recorded]
  constructor
  · unfold span; rw [source]; exact Nat.le_of_add_le_add_right bound
  · have test : (NativeRoundedWide.data q).get x=(if 0<NativeShellLinks.envelope q x then
        let xs := (NativePaddedGrids.grids (I) P).get (block (I) a)
        ((xs[i]?).getD 0,(xs[i+2*NativeRoundedWide.exponent N]?).getD 0) else (0,0)) := Vector.getElem_ofFn _
    have room : i≤NativePaddedGrids.width (I) P (block (I) a) :=
      (Nat.le_add_right i P).trans ((NativePaddedGrids.position_at (I) P (NativeShortMesh.positive_exponent q) live).1)
    simp only [W,test,ite_eq_left pen,base,source]
    exact NativePaddedGrids.grid_read (I) P _ _ room

theorem volume : (∑c : Class q,span q c)≤2*NativeShortCodes.size q*(I).exponent := by
  let w (a : Block (I)) := (2*((NativeNearComponents.groups (I)).get a).length)*(I).exponent
  have eq : (∑c : Class q,span q c)=∑a∈Finset.univ.image (short q),w a := by
    rw [Finset.sum_image (fun _ _ _ _ z => (packed q).unique z)]; rfl
  rw [eq]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (NativeNearTables.additions (I))

end UndirectedSSSP.NativeBroadSites
