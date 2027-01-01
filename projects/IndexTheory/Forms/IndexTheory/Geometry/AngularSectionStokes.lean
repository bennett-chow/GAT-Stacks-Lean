import IndexTheory.Geometry.AngularTransgression
import IndexTheory.Integration.SmoothDomainStokes

/-! # Stokes for an actual unit tangent section over a compact smooth domain -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.AngularForm
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] {K : Set M}
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (Euclidean4 × Euclidean4) - finrank ℝ ℝ) → ℝ)

/-- For an actual unit tangent section over a compact smooth domain, the Euler
integral plus its outward-oriented angular boundary integral is zero. The
projection equation ties the section to the same domain throughout. -/
theorem integral_euler_add_boundary_section_eq_zero
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∀ (u : C^∞⟮𝓡∂ 4, K; SModel, MetricUnitTangent g⟯),
      projection g ∘ u = (Subtype.val : K → M) →
    integralTopFormOn g o (EulerForm.four g o) K +
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ 4) K)
        (u.contMDiff.comp boundaryInclusion_contMDiff) (four g o)) = 0 := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  intro u hu
  let α := DifferentialForm.pullback u u.contMDiff (four g o)
  let β := DifferentialForm.pullback (Subtype.val : K → M) C.contMDiff_subtype_val
    (EulerForm.four g o)
  have hd : DifferentialForm.pullback u u.contMDiff
      (DifferentialForm.exteriorDerivative (four g o)) = -β := by
    rw [exteriorDerivative_four]
    change DifferentialForm.pullback u u.contMDiff
      ((-1 : ℝ) • DifferentialForm.pullback (projection g) (projection g).contMDiff
        (EulerForm.four g o)) = (-1 : ℝ) • β
    rw [DifferentialForm.pullback_smul,← DifferentialForm.pullback_comp]
    simp only [hu,β]
  have hStokes := integralTopForm_eq_boundary_of_exteriorDerivativeAtInterior
    (C.inducedMetric g) (C.orientation o) α (-β) (by
      intro x hx
      rw [← hd]
      exact (DifferentialForm.exteriorDerivativeAtInterior_pullback u u.contMDiff
        (four g o) x hx))
  rw [integralTopForm_neg,C.integralTopForm_inclusion hK.isClosed g o] at hStokes
  change _ = integralTopForm _ _ (DifferentialForm.pullback
    (boundaryInclusion (𝓡∂ 4) K) boundaryInclusion_contMDiff
    (DifferentialForm.pullback u u.contMDiff (four g o))) at hStokes
  rw [← DifferentialForm.pullback_comp] at hStokes
  linarith

end IndexTheory.AngularForm
