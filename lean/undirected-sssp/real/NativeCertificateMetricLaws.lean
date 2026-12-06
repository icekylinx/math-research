import NativeCertificateMetricCache

/-! The actual cached numerical quote obeys the tree metric laws,
including at isolated names and across the indexing root. Physical
realization is used only within a genuine certificate component. -/

noncomputable section
namespace UndirectedSSSP.NativeCertificateMetricLaws
open scoped NNReal
open NativeMergeHierarchy (State Valid Link)
variable {n : Nat} {I W : Type*}
variable (state : State n I W) (valid : Valid state) (fee : Link n I W→ℝ≥0)

theorem exact (x y : Fin n) : NativeCertificateMetricCache.query state valid fee x y=
    NativeTreeMetricIndex.distance (NativeCertificateGraph.edges fee (NativeCertificateGraph.entries (NativeMergeHierarchy.forest state)))
      (NativeCertificateMetricCache.rooted state valid fee).tree x.castSucc y.castSucc := by
  apply NativeTreeMetricIndex.exact _ (NativeCertificateMetricCache.rooted state valid fee).valid
  · rw [(NativeCertificateMetricCache.rooted state valid fee).allSites]
    exact Finset.mem_univ _
  · rw [(NativeCertificateMetricCache.rooted state valid fee).allSites]
    exact Finset.mem_univ _

theorem self (x : Fin n) : NativeCertificateMetricCache.query state valid fee x x=0 := by
  rw [exact,NativeTreeMetricIndex.self]

theorem symmetric (x y : Fin n) :
    NativeCertificateMetricCache.query state valid fee x y=NativeCertificateMetricCache.query state valid fee y x := by
  rw [exact,exact]
  exact NativeTreeMetricIndex.symmetric ..

theorem triangle (x y z : Fin n) :
    NativeCertificateMetricCache.query state valid fee x z≤NativeCertificateMetricCache.query state valid fee x y+
      NativeCertificateMetricCache.query state valid fee y z := by
  rw [exact,exact,exact]
  exact NativeTreeMetricIndex.triangle ..

end UndirectedSSSP.NativeCertificateMetricLaws
