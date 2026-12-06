import NativeValueLookup
import NativeNearComponents
import NativeGrantNames

/-! Resolve each positive stem price to an actual body grant or the shared
floor. The prefix envelope supplies attainment. A local sorted table of
seven-doubling grant prices recovers a site name even when several
grants have exactly the same value. No global real sorting is used. -/
noncomputable section
namespace UndirectedSSSP.NativeStemNames
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (prepared geometry positive)
open NativeRadialCompiler (parameters)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "K" => (P).block
private abbrev bodies := BodyAssembly.bodySites (G).owner.get
private abbrev fixed := NativeShellBudgets.baseTable (NativeRoles.table (G))
private abbrev key (i : Fin N) := NativeNearComponents.twice 7 ((G).budget.get i)

def tables := (bodies q).map (NativeValueLookup.build (key q))
private abbrev table (j : Fin (G).bodyCount) := ((tables q).get j).1

theorem table_at (j : Fin (G).bodyCount) : (tables q).get j=NativeValueLookup.build (key q) ((bodies q).get j) :=
  Vector.getElem_map _ j.isLt

theorem body_bound (j : Fin (G).bodyCount) : ((bodies q).get j).length≤K := by
  rw [HandledBodyAssembly.bodySites_length_eq_filter]
  exact ((HardeningPipeline.geometry_body_size (prepared q (P)) (positive q) (P).blockPositive (P).half (P).halfPositive
    (P).candidate (P).comparable (P).guard 0 (P).floor j).le).trans_eq (NativeRadialCompiler.half_block N)

def queries :=
  let tabs := tables q
  let f := fixed q
  Vector.ofFn (fun x => match (G).owner.get x with
    | none => (none,0)
    | some j => NativeValueLookup.read (key q) (tabs.get j).1 x (f.get x))

theorem cost_key (x : Fin N) : key q x=128*(G).budget.get x := by
  rw [key,NativeNearComponents.twice_eq]
  norm_num

theorem named {x : Fin N} (live : 0<(fixed q).get x) :
    ∃i,((queries q).get x).1=some i ∧ (fixed q).get x=128*(G).budget.get i := by
  obtain ⟨j,atBody⟩ : ∃j,(G).owner.get x=some j := by
    cases h : (G).owner.get x with
    | none => exact (live.ne' (NativeShellBudgets.base_unowned (G) x h).2.2).elim
    | some j => exact ⟨j,rfl⟩
  have soft : ((NativeRoles.table (G)).get x).hard=false := by
    cases h : ((NativeRoles.table (G)).get x).hard with
    | false => rfl
    | true => exact (live.ne' (NativeShellBudgets.base_hard _ x h)).elim
  obtain ⟨a,member,amount⟩ := NativeShellBudgets.base_attains_budget (G) x j atBody soft
  have value : key q a=(fixed q).get x := by
    rw [cost_key]
    exact_mod_cast amount.symm
  let xs := (bodies q).get j
  let sorted := NativeValueLookup.build (key q) xs
  have present : a∈sorted.1 := Array.mem_toList_iff.mp ((NativeValueLookup.perm (key q) xs).mem_iff.mpr member)
  obtain ⟨i,looked,_,eq⟩ := NativeValueLookup.found (key q) sorted.1 x ((fixed q).get x)
    (NativeValueLookup.sorted (key q) xs) ⟨a,present,value⟩
  refine ⟨i,?_,eq.symm.trans (cost_key q i)⟩
  unfold queries
  rw [show (Vector.ofFn _).get x=_ from Vector.getElem_ofFn x.isLt,atBody]
  change (NativeValueLookup.read _ ((tables q).get j).1 _ _).1=some i
  rw [table_at q j]
  exact looked

theorem comparisons :
    (∑ j : Fin (G).bodyCount,((tables q).get j).2)+(∑ x : Fin N,((queries q).get x).2)≤2*(N*Accounting.L N) := by
  have cells (j : Fin (G).bodyCount) : (table q j).size=((bodies q).get j).length := by
    have same := (NativeValueLookup.perm (key q) ((bodies q).get j)).length_eq
    simpa only [table,table_at,Array.length_toList] using same
  have sorts : (∑ j : Fin (G).bodyCount,((tables q).get j).2)≤N*Accounting.L N := by
    calc
      _ ≤ ∑ j : Fin (G).bodyCount,((bodies q).get j).length*Accounting.L N := by
        apply Finset.sum_le_sum
        intro j _
        rw [table_at]
        exact NativeValueLookup.sort_work _ _ _ (body_bound q j)
      _ ≤ _ := by rw [←Finset.sum_mul]; exact Nat.mul_le_mul_right _ (BodyEnvelopes.owner_mass _)
  have reads (x : Fin N) : ((queries q).get x).2≤Accounting.L N := by
    unfold queries
    rw [show (Vector.ofFn _).get x=_ from Vector.getElem_ofFn x.isLt]
    split
    · exact Nat.zero_le _
    · rename_i j _
      have size := body_bound q j
      rw [←cells j] at size
      have bound : DyadicTable.bits ((table q j).size-1)≤Accounting.L N := by
        by_cases z : (table q j).size-1=0
        · simp [DyadicTable.bits,z]
        · have small : (table q j).size-1<2^(Accounting.L N) := by
            change (table q j).size≤2^(Accounting.L N) at size
            omega
          rw [DyadicTable.bits,ite_eq_right z]
          exact Nat.succ_le_of_lt ((Nat.log2_lt z).mpr small)
      exact (NativeValueLookup.read_work _ _ _ _).trans bound
  have cost : (∑ x : Fin N,((queries q).get x).2)≤N*Accounting.L N := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun x _ => reads x)
  omega

theorem funded {x : Fin N} (live : 0<(fixed q).get x) :
    ∃i,((queries q).get x).1=some i ∧
    (((NativeGrantNames.bank q).get i=none ∧ (fixed q).get x=128*NativeGrantNames.floorPrice q) ∨
      ∃a∈NativeBoughtForest.roots q,(NativeGrantNames.bank q).get i=some a ∧ (fixed q).get x=128*(G).stage.old.label a) := by
  obtain ⟨i,entry,eq⟩ := named q live
  refine ⟨i,entry,?_⟩
  cases atI : (NativeGrantNames.bank q).get i with
  | none =>
    have value := NativeGrantNames.exact_budget q i
    rw [atI] at value
    exact .inl ⟨rfl,eq.trans (congrArg (128*·) value.symm)⟩
  | some a =>
    have pos : 0<(G).budget.get i := by
      by_contra! zero
      rw [eq,le_antisymm zero zero_le,mul_zero] at live
      exact live.false
    obtain ⟨paid,amount⟩ := NativeGrantNames.funded q atI pos
    exact .inr ⟨a,paid,rfl,eq.trans (congrArg (128*·) amount.symm)⟩

end UndirectedSSSP.NativeStemNames
