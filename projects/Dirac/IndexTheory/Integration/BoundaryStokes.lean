import IndexTheory.Integration.TopFormIntegral
import IndexTheory.Integration.VolumeContraction
import IndexTheory.Integration.VolumeDivergence
import IndexTheory.Integration.BoundaryVolumeForm
import DifferentialGeometry.Analysis.Integration.Measure.Boundary
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.BoundaryContribution.WeightedStokes

/-! # Top-form Stokes with the actual outward-first boundary orientation -/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

noncomputable section

namespace IndexTheory

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [SigmaCompactSpace M]

local notation "J" => 𝓡∂ (n + 1)
local notation "V" => EuclideanSpace ℝ (Fin (n + 1))
local notation "B" => BoundaryManifold J M
local notation "JB" => HasSmoothBoundary.boundaryModel J

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace B := borel B
private local instance : BorelSpace B := ⟨rfl⟩
omit [T2Space M] [SigmaCompactSpace M] in
/-- Boundary restriction of volume contraction has density equal to the actual
outward normal component, with respect to the induced metric. -/
theorem boundary_density_interiorProduct_metricVolumeForm
    (g : SmoothRiemannianMetric J M) (o : ManifoldOrientation J M (n + 1))
    (X : Cₛ^∞⟮J; V, (TangentSpace J : M → Type _)⟯) (x : B) :
    topFormDensity (inducedMetric g) (boundaryOrientation g o)
        (DifferentialForm.pullback (boundaryInclusion J M) boundaryInclusion_contMDiff
          (interiorProduct X (metricVolumeForm g o))) x =
      g.inner (x : M) (outwardNormal g x) (X (x : M)) := by
  apply topFormDensity_eq_of_eq_smul
  rw [DifferentialForm.pullback_apply, interiorProduct_apply, metricVolumeForm_apply]
  change ((metricVolumeFormAt g o (x : M)).curryLeft (X (x : M))).compContinuousLinearMap
    (boundaryInclusionMfderiv x) = _
  rw [boundary_contraction_eq_flux, boundaryVolumeForm_eq_metricVolumeForm, metricVolumeForm_apply]

/-- Stokes for a smooth top form whose interior restriction is the actual
exterior derivative of a smooth codimension-one form. This version also applies
when the existing exterior-derivative API is only bundled on boundaryless spaces. -/
theorem integralTopForm_eq_boundary_of_exteriorDerivativeAtInterior [CompactSpace M]
    (g : SmoothRiemannianMetric J M) (o : ManifoldOrientation J M (n + 1))
    (α : DifferentialForm J M n) (β : DifferentialForm J M (n + 1))
    (hβ : ∀ (x : M) (hx : (𝓡∂ (n + 1)).IsInteriorPoint x),
      β x = DifferentialForm.exteriorDerivativeAtInterior α x hx) :
    integralTopForm g o β = integralTopForm (inducedMetric g) (boundaryOrientation g o)
      (DifferentialForm.pullback (boundaryInclusion J M) boundaryInclusion_contMDiff α) := by
  let X := metricVolumeContractionInv g o α
  have hX : interiorProduct X (metricVolumeForm g o) = α :=
    interiorProduct_metricVolumeContractionInv g o α
  have hae : ∀ᵐ x : M ∂riemannianVolumeMeasure (I := J) (M := M) g, (𝓡∂ (n + 1)).IsInteriorPoint x := by
    have hh := measure_eq_zero_iff_ae_notMem.mp (riemannianVolumeMeasure_boundary_eq_zero g)
    filter_upwards [hh] with x hx
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx
  have hleft : integralTopForm g o β =
      ∫ x, divergenceGWithBoundary g X x ∂riemannianVolumeMeasure (I := J) (M := M) g := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    apply topFormDensity_eq_of_eq_smul
    rw [hβ x hx, ← hX, exteriorDerivativeAtInterior_interiorProduct_metricVolumeForm]
    rw [divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint g X hx]
  have hright : integralTopForm (inducedMetric g) (boundaryOrientation g o)
        (DifferentialForm.pullback (boundaryInclusion J M) boundaryInclusion_contMDiff α) =
      ∫ x : B, g.inner (x : M) (outwardNormal g x) (X (x : M)) ∂surfaceMeasure g := by
    rw [← hX]
    apply integral_congr_ae
    filter_upwards with x
    exact boundary_density_interiorProduct_metricVolumeForm g o X x
  rw [hleft, hright]
  exact integral_divergence_g_with_boundary_eq_surfaceMeasure_flux g X

end IndexTheory
