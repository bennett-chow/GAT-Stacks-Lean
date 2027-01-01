import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Interior
import DifferentialGeometry.Topology.VectorField.Transport
import DifferentialGeometry.Bundle.Frame

/-! # Extending a smooth domain field near an interior point -/
noncomputable section
open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
  {K : Set M} (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)

/-- Near an interior point, a smooth domain field is the restriction of an
actual globally smooth ambient field. The germ equation fixes the inclusion
map and the actual original field. No behavior away from the germ is asserted. -/
theorem exists_smooth_ambient_field_germ :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (V : (x : K) → TangentSpace (𝓡∂ (n+1)) x)
      (_ : ContMDiff (𝓡∂ (n+1)) (𝓡∂ (n+1)).tangent ∞
        (fun x => (⟨x,V x⟩ : TangentBundle (𝓡∂ (n+1)) K)))
      (p : K), p.val ∈ interior K →
    ∃ (Z : (x : M) → TangentSpace (𝓡 (n+1)) x),
      ContMDiff (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
        (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 (n+1)) M)) ∧
      ∀ᶠ x in 𝓝 p.val, ∀ hx : x ∈ K, Z x =
        mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) ⟨x,hx⟩ (V ⟨x,hx⟩) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro V hV p hp
  let f := C.interiorPartialDiffeomorph p
  let W := _root_.VectorField.mpullback (𝓡 (n+1)) (𝓡∂ (n+1)) f.symm V
  have hW : ContMDiffOn (𝓡 (n+1)) (𝓡 (n+1)).tangent ∞
      (fun x => (⟨x,W x⟩ : TangentBundle (𝓡 (n+1)) M)) (interior K) :=
    VectorField.contMDiffOn_mpullback_partialDiffeomorph f.symm (by simp) hV.contMDiffOn
  obtain ⟨Z,hZ⟩ := exists_contMDiffSection_eqOn_nhd
    (I := 𝓡 (n+1)) (F := EuclideanSpace ℝ (Fin (n+1)))
    (s := fun _ : Unit => W) (fun _ => hW) isOpen_interior hp
  refine ⟨Z (),(Z ()).contMDiff,?_⟩
  filter_upwards [hZ,isOpen_interior.mem_nhds hp] with x hx hxI
  intro hxK
  rw [hx ()]
  change (mfderiv (𝓡 (n+1)) (𝓡∂ (n+1)) f.symm x).inverse
    (V (f.symm x)) = _
  rw [VectorField.inverse_mfderiv_partialDiffeomorph f.symm (by simp) hxI]
  have he : f.symm x = (⟨x,hxK⟩ : K) := by
    change f.symm (f ⟨x,hxK⟩) = ⟨x,hxK⟩
    exact f.left_inv hxI
  rw [he]
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
