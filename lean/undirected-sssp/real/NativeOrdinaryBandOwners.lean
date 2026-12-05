import NativeColdBands

/-! Locate any physical index inside one of the contiguous child bands. -/
namespace UndirectedSSSP.NativeOrdinaryBandOwners
open NativeColdIntervals (Range Includes)
open NativeSplitBlocks (Index)
variable {h m : Nat} {r : Range h} (b : NativeColdBands.Children r m)

theorem contains (x : Index h) (inside : Includes r x) : ∃i,Includes (b.row i) x := by
  have prefix_ (i : Fin (m+1)) : x.val≤(b.row i).last.val → ∃j,Includes (b.row j) x := by
    induction i using Fin.induction with
    | zero =>
      intro upper
      exact ⟨0,by simpa [NativeColdBands.Children.row,NativeColdBands.Children.lower] using inside.1,upper⟩
    | succ i ih =>
      intro upper
      by_cases earlier : x.val≤(b.row i.castSucc).last.val
      · exact ih earlier
      · have edge := b.adjacent i
        exact ⟨i.succ,by omega,upper⟩
  apply prefix_ (Fin.last m)
  simpa [NativeColdBands.Children.row,NativeColdBands.Children.upper] using inside.2

end UndirectedSSSP.NativeOrdinaryBandOwners
