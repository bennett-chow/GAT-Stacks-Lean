import Continuation.KirbySiebenmannNativeFiberBundle.All

/-! Recover the actual geometric fibers and their paired total space from the constructed bundle. -/
noncomputable section
open Bundle Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

example {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] :
    ∃ N : Opens (M × M), ∃ hN : ∀ x : M, (x, x) ∈ N,
      let _ := diagonalNeighborhoodTotalTopology Model4 N
      ∃ H : TotalSpace Model4 (diagonalNeighborhoodFiber N) ≃ₜ N,
        (∀ z, (H z).val = (z.proj, z.snd.val)) ∧
        (∀ x : M, Nonempty ({y : M // (x, y) ∈ N} ≃ₜ Model4)) ∧
        ∀ x : M, (H (⟨x, ⟨x, hN x⟩⟩ : TotalSpace Model4 (diagonalNeighborhoodFiber N))).val =
          (x, x) := by
  obtain ⟨N, hN, b, _⟩ := exists_native_diagonal_fiber_bundle (M := M)
  let _ := diagonalNeighborhoodTotalTopology Model4 N
  let _ := b
  exact ⟨N, hN, diagonalNeighborhoodPairHomeomorph Model4 N, fun _ => rfl,
    fun x => ⟨FiberBundle.homeomorphAt Model4 (diagonalNeighborhoodFiber N) x⟩, fun _ => rfl⟩
