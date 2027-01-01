import Continuation.DeterminantOrientation.Donor.ManifoldOrientation
import Continuation.DeterminantOrientation.Donor.TopFormContinuity
import Continuation.SpinCCompatibility.Donor.MetricCoframe4
import Mathlib.Analysis.InnerProductSpace.Orientation

/-! Original fiber metric-volume value and orthonormal normalization, without the
smooth top-form, density, or integration construction. -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private def metricVolumeFormAtFinrank (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) (x : M) :
    TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  exact {
    toAlternatingMap := (o.orientation x).volumeForm
    cont := DifferentialGeometry.ContinuousAlternatingMap.continuous_topForm rfl _ }
private theorem metricVolumeFormAt_apply_orthonormalBasisFinrank
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.toBasis.orientation = o.orientation x → metricVolumeFormAtFinrank g o x b = 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  intro b hb
  change (o.orientation x).volumeForm b = 1
  rw [(o.orientation x).volumeForm_robust b hb]
  exact b.toBasis.det_self
/-- The metric top form determined by the given orientation. The degree is read
from the orientation's dimension certificate, so no definitional dimension
identification is required by consumers. -/
def metricVolumeFormAt {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ := by
  have hn := o.dimension_eq
  subst n
  exact metricVolumeFormAtFinrank g o x
theorem metricVolumeFormAt_apply_orthonormalBasis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x),
      b.toBasis.orientation = o.orientation x → metricVolumeFormAt g o x b = 1 := by
  have hn := o.dimension_eq
  subst n
  exact metricVolumeFormAt_apply_orthonormalBasisFinrank g o x
/-- Metric-explicit normalization, avoiding any inner-product instance at the
consumer's call site. -/
theorem metricVolumeFormAt_apply_basis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    metricVolumeFormAt g o x b = 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have horth : Orthonormal ℝ b := orthonormal_iff_ite.mpr hON
  have h := metricVolumeFormAt_apply_orthonormalBasis g o x (b.toOrthonormalBasis horth)
    (by simpa only [Basis.toBasis_toOrthonormalBasis] using hpos)
  simpa only [Basis.coe_toOrthonormalBasis] using h

end IndexTheory
