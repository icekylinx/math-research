import NativeLocalMacroIndex
import NativeNearComponents
import DictionaryStretch

/-! Cache both the coarse owner's detour price and its twice-distortion
multiple at the realized numerical name. Parallel physical lookups read
one address. All scalar multiplications in these two prices use only
additions, once at each occupied dictionary name. -/
noncomputable section
namespace UndirectedSSSP.NativeNamedScale
open scoped NNReal
open DictionaryRun (Input)
variable {p r : Nat} (G : Input p r)
abbrev Slot := Fin (DictionaryRun.count G*(DictionaryRun.top G+1))

def multiplier (p r : Nat) := 31496000000000*(CoarseDictionary.width p r)^10

def multiply (k : Nat) (x : ℝ≥0) : ℝ≥0 × Nat :=
  let out := NativeLocalMacroIndex.times (Accounting.bits k) k x
  ⟨⟨out.1,by rw [show out.1=(k:ℝ)*x from NativeLocalMacroIndex.times_eq _ _ _ Nat.lt_log2_self]; positivity⟩,out.2⟩

theorem product (k : Nat) (x : ℝ≥0) : (multiply k x).1=k*x := by
  apply NNReal.eq
  change (NativeLocalMacroIndex.times (Accounting.bits k) k (x:ℝ)).1=(((k:ℝ≥0)*x:ℝ≥0):ℝ)
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  exact NativeLocalMacroIndex.times_eq _ _ _ Nat.lt_log2_self

structure Price where
  raw : ℝ≥0
  twiceScaled : ℝ≥0
  additions : Nat

def scale (k j : Nat) (x : ℝ≥0) : Price :=
  let base := multiply k x
  ⟨base.1,NativeNearComponents.twice (j+1) base.1,base.2+(j+1)⟩

theorem amount (k j : Nat) (x : ℝ≥0) : (scale k j x).raw=k*x ∧ (scale k j x).twiceScaled=2^(j+1)*(k*x) ∧
    (scale k j x).additions≤2*Accounting.bits k+j+1 := by
  refine ⟨product k x,?_,?_⟩
  · change NativeNearComponents.twice (j+1) (multiply k x).1=_
    rw [NativeNearComponents.twice_eq,product]
  · have h := NativeLocalMacroIndex.times_work (Accounting.bits k) k (x:ℝ)
    change (NativeLocalMacroIndex.times (Accounting.bits k) k (x:ℝ)).2+(j+1)≤_
    omega

def addresses : Vector (Slot G) r :=
  let chosen := (CoarseDictionary.final G).ids
  let top := DictionaryRun.top G
  let bands := Vector.ofFn (DictionaryRun.bandId G)
  let levels := Vector.ofFn (fun h => DictionaryRun.profile G h)
  Vector.ofFn (fun e =>
    let band := bands.get e
    let l := DictionaryProbe.common G.edges chosen (levels.get band) top e
    DictionaryRun.index G (band,⟨min l top,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩))

private theorem getFn {n : Nat} {A : Type*} (f : Fin n → A) (i : Fin n) : (Vector.ofFn f).get i=f i := Vector.getElem_ofFn _
private theorem getMap {n : Nat} {A B : Type*} (f : A → B) (xs : Vector A n) (i : Fin n) :
    (xs.map f).get i=f (xs.get i) := Vector.getElem_map _ i.isLt

theorem address (e : Fin r) : (addresses G).get e=CoarseDictionary.address G e := by
  unfold addresses
  simp only [getFn]
  rfl

structure Bank (j : Nat) where
  names : Vector (Slot G) r
  values : Vector (Option Price) (DictionaryRun.count G*(DictionaryRun.top G+1))
  actual : names=addresses G
  priced : values=(SupportNames.table (fun i => (G.edges.get i).weight) names.get).map
    (fun o => o.map (fun i => scale (multiplier p r) j (G.edges.get i).weight))

def build (j : Nat) : Bank G j :=
  let names := addresses G
  let data := SupportNames.table (fun i => (G.edges.get i).weight) names.get
  let k := multiplier p r
  ⟨names,data.map (fun o => o.map (fun i => scale k j (G.edges.get i).weight)),rfl,rfl⟩

variable {G} {j : Nat} (b : Bank G j)

theorem read (i : Fin r) :
    ∃q,b.values.get (b.names.get i)=some q ∧ q.raw=multiplier p r*CoarseDictionary.name G i ∧
      q.twiceScaled=2^(j+1)*q.raw ∧ q.additions≤2*Accounting.bits (multiplier p r)+j+1 := by
  have exactName : b.names.get=CoarseDictionary.address G := by
    rw [b.actual]; funext e; exact address G e
  let rep := CoarseDictionary.representative G i
  have actual := (CoarseDictionary.name_spec G i).1
  let q := scale (multiplier p r) j (G.edges.get rep).weight
  have atI : b.values.get (b.names.get i)=some q := by
    rw [exactName,b.priced]
    simp only [getMap]
    change Option.map _ ((SupportNames.table (fun e => (G.edges.get e).weight) b.names.get).get (CoarseDictionary.address G i))=some q
    rw [exactName,show (SupportNames.table (fun e => (G.edges.get e).weight) (CoarseDictionary.address G)).get (CoarseDictionary.address G i)=some rep from actual]
    rfl
  have values := amount (multiplier p r) j (G.edges.get rep).weight
  exact ⟨q,atI,values.1,values.1.symm ▸ values.2.1,values.2.2⟩

def lookup (i : Fin r) : Price := (b.values.get (b.names.get i)).get (by
  obtain ⟨q,hit,_⟩ := read b i; simp [hit])

theorem lookup_eq (i : Fin r) :
    (lookup b i).raw=multiplier p r*CoarseDictionary.name G i ∧ (lookup b i).twiceScaled=2^(j+1)*(lookup b i).raw := by
  obtain ⟨q,hit,raw,wide,_⟩ := read b i
  rw [show lookup b i=q from Option.get_of_mem _ hit]; exact ⟨raw,wide⟩

theorem route (i : Fin r) :
    ∃w,OriginalOutput.OriginalWalk (PhysicalSpanner.mask G.edges (CoarseDictionary.final G).ids.toFinset)
      (G.edges.get i).left (G.edges.get i).right w ∧ w≤(lookup b i).raw := by
  obtain ⟨_,_,_,w,path,paid⟩ := DictionaryStretch.named_detour G i
  exact ⟨w,path,(lookup_eq b i).1.symm ▸ paid⟩

end UndirectedSSSP.NativeNamedScale
