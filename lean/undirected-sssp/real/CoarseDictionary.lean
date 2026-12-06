import MatchingProgram

/-! The deterministic dictionary on positive, loop-free original requests.
The program computes the forest, bands, matching buckets, all support
updates, the final sparse metrics and the attained numerical name table. -/
namespace UndirectedSSSP.CoarseDictionary
open scoped NNReal
open Finset
open OriginalOutput (OriginalWalk)
open DictionaryRun (Input Stage)
variable {n m : Nat}

def width (n m : Nat) := (n+m+2).log2+1
def degree (n m : Nat) := 2^((width n m ^ 4).log2+1)
def cutoffExponent (n m : Nat) := (1024*degree n m*width n m^2).log2+1

theorem degree_positive (n m : Nat) : 0<degree n m := Nat.two_pow_pos _

noncomputable section
def batches (G : Input n m) := MatchingProgram.jobs G (degree n m) (degree_positive n m)
def final (G : Input n m) :=
  DictionaryRun.execute G (cutoffExponent n m) ⟨PermanentBands.handles G.edges,0⟩ (batches G)

theorem complete (G : Input n m) :
    DictionaryRun.core G⊆(final G).ids.toFinset ∧
      ∀ i, DictionaryRun.Routed G (final G).ids (final G).bound i := by
  let first : Stage m := ⟨PermanentBands.handles G.edges,0⟩
  obtain ⟨saved,_,routes⟩ := DictionaryRun.trace G (cutoffExponent n m) first Subset.rfl (batches G)
  refine ⟨saved,?_⟩
  intro i
  obtain ⟨b,scheduled,inside⟩ := MatchingProgram.scheduled G (degree n m) (degree_positive n m) i
  exact routes b scheduled i inside

attribute [irreducible] final

def tag (G : Input n m) (i : Fin m) : DictionaryRun.Key G :=
  (DictionaryRun.bandId G i,⟨min (DictionaryRun.requestLevel G (final G).ids i) (DictionaryRun.top G),
    Nat.lt_succ_of_le (Nat.min_le_right ..)⟩)

theorem tag_level (G : Input n m) (i : Fin m) : (tag G i).2.val=DictionaryRun.requestLevel G (final G).ids i :=
  Nat.min_eq_left (DictionaryProbe.actual G.edges (final G).ids (complete G).1 (DictionaryRun.geom G i)).choose_spec.2.2.2

def address (G : Input n m) (i : Fin m) := DictionaryRun.index G (tag G i)
def table (G : Input n m) := SupportNames.table (fun i => (G.edges.get i).weight) (address G)
def representative (G : Input n m) (i : Fin m) := ((table G).get (address G i)).getD i
def name (G : Input n m) (i : Fin m) := (G.edges.get (representative G i)).weight

theorem name_spec (G : Input n m) (i : Fin m) :
    (table G).get (address G i)=some (representative G i) ∧
    address G (representative G i)=address G i ∧ name G i≤(G.edges.get i).weight := by
  obtain ⟨j,found,tagged,cheap⟩ := SupportNames.witness (fun i => (G.edges.get i).weight) (address G) i
  have r : representative G i=j := by simp [representative,table,found]
  exact ⟨r ▸ found,r ▸ tagged,by simpa [name,r] using cheap⟩

theorem same_value (G : Input n m) {i j : Fin m} (equal : address G i=address G j) :
    DictionaryProbe.value G.edges (final G).ids (DictionaryRun.classBand G i) (DictionaryRun.top G) i=
    DictionaryProbe.value G.edges (final G).ids (DictionaryRun.classBand G j) (DictionaryRun.top G) j := by
  have keyEq : tag G i=tag G j := DictionaryRun.address_injective G equal
  have b : (tag G i).1=(tag G j).1 := congrArg Prod.fst keyEq
  have lev := (tag_level G i).symm.trans ((congrArg (fun k : DictionaryRun.Key G => k.2.val) keyEq).trans (tag_level G j))
  have b' : DictionaryRun.classBand G i=DictionaryRun.classBand G j := congrArg (DictionaryRun.profile G) b
  change 2*DictionaryProbe.factor G.edges _ _ _*BandOracle.step _ (DictionaryRun.requestLevel G _ i)=
      2*DictionaryProbe.factor G.edges _ _ _*BandOracle.step _ (DictionaryRun.requestLevel G _ j)
  rw [b',lev]


theorem dictionary (G : Input n m) (i : Fin m) :
    let j := representative G i
    (table G).get (address G i)=some j ∧ name G i=(G.edges.get j).weight ∧ name G i≤(G.edges.get i).weight ∧
      ∃ w, OriginalWalk (PhysicalSpanner.mask G.edges (final G).ids.toFinset) (G.edges.get i).left (G.edges.get i).right w ∧
        w≤4*DictionaryProbe.factor G.edges (final G).ids (DictionaryRun.classBand G j) (DictionaryRun.top G) *
          ((final G).bound*name G i) := by
  let j := representative G i
  obtain ⟨found,same,cheap⟩ := name_spec G i
  obtain ⟨retains,routed⟩ := complete G
  obtain ⟨w,tour,low,_,_⟩ := DictionaryProbe.actual G.edges _ retains (DictionaryRun.geom G i)
  obtain ⟨_,_,_,upper,_⟩ := DictionaryProbe.actual G.edges _ retains (DictionaryRun.geom G j)
  obtain ⟨cost,path,cap⟩ := routed j
  have joint := same_value G same
  rw [←joint] at low
  exact ⟨found,rfl,cheap,w,tour,low.trans ((upper _ path).trans (mul_le_mul_of_nonneg_left cap zero_le))⟩

end
end UndirectedSSSP.CoarseDictionary
