import NativeSubatomBlockWork
import NativeGateRangeAssembly

/-! Register one price range per positive finite gate, one interval per
aligned ordinary component, and one anchor per positive corridor. The
classifying scan supplies a corridor ordinal for each registered range.
All price bounds use that very ordinal, so bundling by direct address
preserves the polynomial spread of the attained endpoints. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomBandQueries
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block base)
open NativeSubatomBlockWindows (Mode maxima)
open NativeSubatomMacroSpread (factor)
open NativeSubatomGateThreshold (theta)
open NativeSubatomCorridorNames (Slot)
open NativeGateRangeAssembly (Query)
open NativeLocalGatePass (Price)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "C" => (NativeSubatomCorridorNames.rows es conn s).length
local notation "B" => Block es conn s j
local notation "K" => factor es conn s j
local notation "names" => NativeSubatomWindowOrigins.feeNames es conn s j

def anchors := (NativeSubatomCorridorNames.rows es conn s).toArray.toVector.map (fun row => (es.get row.id).weight)

theorem anchor (i : Slot es conn s) : ((anchors es conn s).get i:ℝ)=((NativeSubatomCorridorNames.rows es conn s).get i).height := by
  rw [show (anchors es conn s).get i=_ from Vector.getElem_map _ i.isLt]
  change ((es.get ((NativeSubatomCorridorNames.rows es conn s).get i).id).weight:ℝ)=_
  obtain ⟨a,_,eq⟩ := List.mem_map.mp (show (NativeSubatomCorridorNames.rows es conn s).get i∈(NativeSubatomCorridorNames.sorted es conn s).map (NativeSubatomCorridorNames.original es) from List.get_mem _ i)
  rw [←eq]
  rfl

def singleton {k : Nat} (name : Fin k) (p : ℝ≥0) : Option (Query k) :=
  if p=0 then none else some ⟨name,p,p⟩

def gate {k : Nat} (name : Option (Fin k)) (t : Price) : Option (Query k) := do
  let p ← t
  let i ← name
  singleton i p

def interval {k : Nat} (mode : Mode k) (z h : ℝ≥0) : Option (Query k) :=
  match mode with
  | .aligned i => some ⟨i,z,max z h⟩
  | _ => none

def gates :=
  let fees := theta es conn s j
  let tags := names
  (List.finRange (4*n)).filterMap fun x => gate (tags.get x) (fees.get x)

def blocks :=
  let tags := NativeSubatomBlockWork.evaluate es conn s j
  let minR := base es conn s j
  let maxE := maxima es conn s j
  (List.finRange (NativeBareComponents.partition (NativeSubatomGateRows.edges es conn s j) (NativeGateBlockSweep.flags (NativeSubatomGateRows.edges es conn s j) (NativeSubatomGateRows.ranks es conn s j))).1).filterMap fun c =>
    interval (tags.get c).1 (minR.get c) (maxE.get c)

def corridors :=
  let prices := anchors es conn s
  (List.finRange C).filterMap fun i => singleton i (prices.get i)

def queries := gates es conn s j ++ blocks es conn s j ++ corridors es conn s

def Valid (w : Query C) : Prop :=
  let σ := (anchors es conn s).get w.name
  0<w.lower ∧ w.lower≤w.price ∧ σ≤2*K^4*w.lower ∧ w.price≤K^8*(n:ℝ≥0)^3*σ

theorem gateValid (x : Fin (4*n)) {w : Query C} (read : gate ((names).get x) ((theta es conn s j).get x)=some w) :
    Valid es conn s j w := by
  cases val_ : (theta es conn s j).get x with
  | none => simp [gate,val_] at read
  | some p =>
    obtain ⟨i,atName,l,u⟩ := NativeSubatomWindowOrigins.complete es conn s j x val_
    rw [val_,atName] at read
    change singleton i p=some w at read
    by_cases z : p=0
    · simp [singleton,z] at read
    · simp only [singleton,ite_eq_right z,Option.some.injEq] at read
      subst w
      have a : (anchors es conn s).get i≤p := by
        rw [←anchor] at l
        exact_mod_cast l
      have b : p≤K^4*(n:ℝ≥0)^3*(anchors es conn s).get i := by
        rw [←anchor] at u
        exact_mod_cast u
      have one := NativeSubatomMacroSpread.one es conn s j
      refine ⟨bot_lt_iff_ne_bot.mpr z,le_rfl,a.trans ?_,b.trans ?_⟩
      · calc
          _ = 1*p := (one_mul _).symm
          _ ≤ _ := by gcongr; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one)
      · gcongr
        decide

theorem blockValid (c : B) {w : Query C} (read : interval ((NativeSubatomBlockWork.evaluate es conn s j).get c).1
    ((base es conn s j).get c) ((maxima es conn s j).get c)=some w) : Valid es conn s j w := by
  rw [(NativeSubatomBlockWork.read es conn s j c).1] at read
  cases tag : (NativeSubatomBlockWindows.modes es conn s j).get c with
  | zero => simp [tag,interval] at read
  | isolated => simp [tag,interval] at read
  | aligned i =>
    simp only [tag,interval,Option.some.injEq] at read
    subst w
    obtain ⟨pos,_,first,low,up⟩ := NativeSubatomBlockWindows.aligned es conn s j c i tag
    rw [←anchor] at first low up
    refine ⟨pos,le_max_left _ _,by exact_mod_cast first,max_le ?_ (by exact_mod_cast up)⟩
    apply (show (base es conn s j).get c≤K^4*(n:ℝ≥0)^3*(anchors es conn s).get i by exact_mod_cast low).trans
    gcongr <;> first | exact NativeSubatomMacroSpread.one es conn s j | decide

theorem corridorValid (i : Slot es conn s) {w : Query C} (read : singleton i ((anchors es conn s).get i)=some w) :
    Valid es conn s j w := by
  by_cases z : (anchors es conn s).get i=0
  · simp [singleton,z] at read
  · simp only [singleton,ite_eq_right z,Option.some.injEq] at read
    subst w
    have one := NativeSubatomMacroSpread.one es conn s j
    have npos : (1:ℝ≥0)≤n := by exact_mod_cast (Nat.zero_lt_of_lt s.isLt)
    let p := (anchors es conn s).get i
    refine ⟨bot_lt_iff_ne_bot.mpr z,le_rfl,?_,?_⟩
    · change p≤2*K^4*p
      conv_lhs => rw [←one_mul p]
      gcongr
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one)
    · change p≤K^8*(n:ℝ≥0)^3*p
      conv_lhs => rw [←one_mul p]
      gcongr
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_pow₀ npos)

theorem valid (w : Query C) (mem : w∈queries es conn s j) : Valid es conn s j w := by
  rcases List.mem_append.mp mem with inside|corr
  · rcases List.mem_append.mp inside with gate_|block
    · obtain ⟨x,_,read⟩ := List.mem_filterMap.mp gate_
      exact gateValid es conn s j x read
    · obtain ⟨c,_,read⟩ := List.mem_filterMap.mp block
      exact blockValid es conn s j c read
  · obtain ⟨i,_,read⟩ := List.mem_filterMap.mp corr
    exact corridorValid es conn s j i read

theorem count : (queries es conn s j).length≤8*n+C := by
  have a : (gates es conn s j).length≤4*n := (List.length_filterMap_le ..).trans_eq List.length_finRange
  have b : (blocks es conn s j).length≤Fintype.card (Block es conn s j) := by
    rw [Fintype.card_fin]
    exact (List.length_filterMap_le ..).trans_eq List.length_finRange
  have c : (corridors es conn s).length≤C := (List.length_filterMap_le ..).trans_eq List.length_finRange
  have d := NativeSubatomBlockWork.pieces es conn s j
  simp only [queries,List.length_append]
  omega

end UndirectedSSSP.NativeSubatomBandQueries
