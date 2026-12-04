import NativeGroupMatch

/-! Semantic projection used only in the acyclicity proof. The executed
graph reads NativeGroupMatch's batch results; it does not run this list
search for its input rows. -/
noncomputable section
namespace UndirectedSSSP.NativeGroupProjection
open NativeMergeHierarchy (Link Class)
open NativeCatalogBoundaries (catalog cut)
open NativeGroupKeys (Member key name)
variable {n b : Nat} {I Q : Type*}

theorem find_unique {A K : Type*} [DecidableEq K] (key : A → K) (unique : Function.Injective key)
    (xs : List A) (a : A) (present : a∈xs) : xs.find? (fun x => decide (key x=key a))=some a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases same : key x=key a
    · obtain rfl := unique same
      simp
    · have tail : a∈xs := (List.mem_cons.mp present).resolve_left (fun eq => same (congrArg key eq.symm))
      simpa [same] using ih tail

def reference (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q))
    (h : Fin (b+1)) (x : Fin n) :=
  (catalog rows).entries.attach.find? (fun a => decide (key rows qs a=
    (h,NativeBucketReceipts.representative rows qs h.val x)))

theorem reference_at (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q))
    (h : Fin (b+1)) (x : Fin n) (a : Member rows) :
    reference rows qs h x=some a ↔ cut rows a=h ∧ x∈a.val.tree.leaves := by
  constructor
  · intro found
    have exact_ := of_decide_eq_true (List.find?_some
      (p:=fun a : Member rows => decide (key rows qs a=(h,NativeBucketReceipts.representative rows qs h.val x))) found)
    have height : cut rows a=h := congrArg Prod.fst exact_
    have names := congrArg Prod.snd exact_
    refine ⟨height,(NativeGroupKeys.identifies rows qs a x).mp ?_⟩
    rw [height]
    exact names
  · rintro ⟨height,inside⟩
    have exact_ : key rows qs a=(h,NativeBucketReceipts.representative rows qs h.val x) := by
      apply Prod.ext height
      have named := (NativeGroupKeys.identifies rows qs a x).mpr inside
      rw [height] at named
      exact named
    unfold reference
    rw [←exact_]
    exact find_unique (key rows qs) (NativeGroupKeys.unique rows qs) _ a (List.mem_attach _ _)

def address (rows : List (Link n I (Fin b))) (a : Member rows) : Fin ((catalog rows).slots+1) :=
  (NativeForestCatalog.node (catalog rows) a).castSucc

theorem address_injective (rows : List (Link n I (Fin b))) : Function.Injective (address rows) := by
  intro a z eq
  apply NativeForestCatalog.node_injective (catalog rows)
  apply Fin.ext
  exact congrArg (fun i : Fin ((catalog rows).slots+1) => i.val) eq

/-- One shared direct-address height array. Unused raw node addresses are
isolated and receive the final boundary. -/
def owners (rows : List (Link n I (Fin b))) : Vector (Fin (b+1)) ((catalog rows).slots+1) :=
  (NativeMergePointers.scatter ((catalog rows).entries.attach.map
    (fun a => (address rows a,cut rows a)))).map (fun h => h.getD ⟨b,by omega⟩)

theorem owner_at (rows : List (Link n I (Fin b))) (a : Member rows) :
    (owners rows).get (address rows a)=cut rows a := by
  unfold owners
  rw [show (Vector.map (fun h : Option (Fin (b+1)) => h.getD ⟨b,by omega⟩)
      (NativeMergePointers.scatter ((catalog rows).entries.attach.map
        (fun a => (address rows a,cut rows a))))).get (address rows a)=
      ((NativeMergePointers.scatter ((catalog rows).entries.attach.map
        (fun a => (address rows a,cut rows a)))).get (address rows a)).getD ⟨b,by omega⟩
    from Vector.getElem_map _ (address rows a).isLt]
  have read := NativeMergePointers.scatter_read
    ((catalog rows).entries.attach.map (fun a => (address rows a,cut rows a)))
    (address rows a) (cut rows a)
    (List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩) (by
      intro h present
      obtain ⟨z,_,eq⟩ := List.mem_map.mp present
      have same := address_injective rows (congrArg Prod.fst eq)
      have value := congrArg Prod.snd eq
      simpa only [same] using value.symm)
  rw [read]
  rfl

def place (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q)) (h : Fin (b+1)) (x : Fin n) :=
  (reference rows qs h x).map (address rows)

theorem placed (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q))
    (h : Fin (b+1)) (x : Fin n) (a : Member rows) (height : cut rows a=h) (inside : x∈a.val.tree.leaves) :
    place rows qs h x=some (address rows a) := by
  rw [place,(reference_at rows qs h x a).mpr ⟨height,inside⟩]
  rfl

theorem same_class (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q))
    (h : Fin (b+1)) (x y : Fin n) (a z : Member rows)
    (ac : cut rows a=h) (zc : cut rows z=h) (ax : x∈a.val.tree.leaves) (zy : y∈z.val.tree.leaves) :
    a=z ↔ Class (NativeIntegerRouting.state rows) (·<h.val) x y := by
  change a=z ↔ Class (NativeIntegerMerge.build (NativeBucketQueries.levels b) rows) (·<h.val) x y
  rw [←NativeBucketReceipts.same rows qs h.val x y]
  have nx := (NativeGroupKeys.identifies rows qs a x).mpr ax
  have ny := (NativeGroupKeys.identifies rows qs z y).mpr zy
  rw [ac] at nx
  rw [zc] at ny
  constructor
  · rintro rfl
    exact nx.symm.trans ny
  · intro same
    apply NativeGroupKeys.unique rows qs
    exact Prod.ext (ac.trans zc.symm) (nx.trans (same.trans ny.symm))

theorem classes (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q))
    (h : Fin (b+1)) (x y : Fin n) (i j : Fin ((catalog rows).slots+1))
    (left : place rows qs h x=some i) (right : place rows qs h y=some j) :
    i=j ↔ Class (NativeIntegerRouting.state rows) (·<h.val) x y := by
  obtain ⟨a,atA,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨z,atZ,rfl⟩ := Option.map_eq_some_iff.mp right
  have ax := (reference_at rows qs h x a).mp atA
  have zy := (reference_at rows qs h y z).mp atZ
  exact ⟨fun equal => (same_class rows qs h x y a z ax.1 zy.1 ax.2 zy.2).mp (address_injective rows equal),
    fun conn => congrArg (address rows) ((same_class rows qs h x y a z ax.1 zy.1 ax.2 zy.2).mpr conn)⟩

end UndirectedSSSP.NativeGroupProjection
