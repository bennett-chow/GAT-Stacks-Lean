import IndexTheory.Topology.CylinderBoundaryFaces

/-! # Smooth time slices of the actual closed cylinder -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {a b : ℝ}
  (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n+1)
    (univ ×ˢ Icc a b : Set (M × ℝ)))

/-- A time slice, smooth up to either endpoint of the closed cylinder. -/
def cylinderSlice (t : ℝ) (ht : t ∈ Icc a b) :
    let _ := C.toChartedSpace
    C^∞⟮𝓡 n, M; 𝓡∂ (n+1), ↥(univ ×ˢ Icc a b : Set (M × ℝ))⟯ := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact ⟨fun x => ⟨(x,t), ⟨mem_univ x,ht⟩⟩,
    (C.contMDiff_iff_subtype_val _).mpr (contMDiff_id.prodMk contMDiff_const)⟩

@[simp] theorem cylinderSlice_apply_val (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
    let _ := C.toChartedSpace
    (C.cylinderSlice t ht x).val = (x,t) := rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
