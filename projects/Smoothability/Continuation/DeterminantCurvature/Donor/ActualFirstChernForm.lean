import Continuation.DeterminantCurvature.Donor.MapComplexTwoForm
import Continuation.DeterminantCurvature.Donor.CurvatureSection

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
open IndexTheory.Index.SmoothDPlus4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedChernFormConsumer
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


variable [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))

/-- The actual unitary determinant curvature is imaginary on every real pair. -/
theorem actualDeterminantCurvature_imaginary (x : M) (v : Fin 2 → TangentSpace I x) :
    star (curvatureForm g q hm hq β x v) = -curvatureForm g q hm hq β x v := by
  rw [curvatureForm_eq]
  change star (determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior β x v) =
    -(determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior β x v)
  rw [star_add, determinantCurvatureValue_imaginary, imaginaryExterior_imaginary]
  abel

/-- The real normalized curvature form c₁(A) = (i/2π) F_A.
No cohomological or integral realization is built into this definition. -/
def actualFirstChernForm : DifferentialForm I M 2 :=
  mapComplexTwoForm ((-(1 / (2 * Real.pi)) : ℝ) • Complex.imCLM)
    (curvatureSection g q hm hq β)

theorem actualFirstChernForm_apply (x : M) (v : Fin 2 → TangentSpace I x) :
    actualFirstChernForm g q hm hq β x v =
      -(1 / (2 * Real.pi)) * (curvatureForm g q hm hq β x v).im := rfl

/-- Exact normalization needed by the heat coefficient, for the same connection. -/
theorem actualFirstChernForm_normalization (x : M) (v : Fin 2 → TangentSpace I x) :
    curvatureForm g q hm hq β x v =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (actualFirstChernForm g q hm hq β x v : ℂ) := by
  have hi := congrArg Complex.re (actualDeterminantCurvature_imaginary g q hm hq β x v)
  have hre : (curvatureForm g q hm hq β x v).re = 0 := by
    simpa only [Complex.star_def, Complex.conj_re, Complex.neg_re,
      CharZero.eq_neg_self_iff] using hi
  apply Complex.ext
  · simp [actualFirstChernForm_apply, Complex.mul_re, hre]
  · simp [actualFirstChernForm_apply, Complex.mul_im, ← mul_assoc, Real.pi_ne_zero]

end IndexTheory.SpinCIndex.ProPublishedChernFormConsumer
end
