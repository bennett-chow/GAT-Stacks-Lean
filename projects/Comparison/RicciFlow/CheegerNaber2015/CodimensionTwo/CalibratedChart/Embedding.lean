import RicciFlow.CheegerNaber2015.CodimensionTwo.CalibratedChart.Domain
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! Realize a prescribed smooth embedded Euclidean disk in calibrated parameter coordinates. -/
noncomputable section
open Manifold Set Metric TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Analysis.Laplacian.MetricExtension
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation:max "Std" e:arg => EuclideanSpace ℝ (Fin (Module.finrank ℝ e))
variable (Φ : PartialDiffeomorph 𝓘(ℝ, Std E) I (Std E) M ∞) {R : ℝ}
  (hR : ball (0 : Std E) R ⊆ Φ.source)

def calibratedPartialDiffeomorph : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
  (toEuclidean (E := E)).toDiffeomorph.toPartialDiffeomorph.trans Φ

omit [IsManifold I ∞ M] in
include hR in
theorem calibratedPartialDiffeomorph_contains :
    (standardizedDisk E R : Set E) ⊆ (calibratedPartialDiffeomorph Φ).source :=
  fun _ hx => ⟨trivial,hR hx⟩

def calibratedImage : Opens M :=
  ⟨(calibratedPartialDiffeomorph Φ) '' (standardizedDisk E R : Set E),
    image_opens_isOpen _ (calibratedPartialDiffeomorph_contains Φ hR)⟩

def calibratedDiffeomorph : Diffeomorph 𝓘(ℝ, E) I (standardizedDisk E R) (calibratedImage Φ hR) ∞ :=
  PartialDiffeomorph.toOpensDiffeo _ (calibratedPartialDiffeomorph_contains Φ hR)

def calibratedEmbedding (x : standardizedDisk E R) : M := Φ (toEuclidean (x : E))

omit [IsManifold I ∞ M] in
include hR in
theorem calibratedEmbedding_smooth :
    ContMDiff 𝓘(ℝ, E) I ∞ (calibratedEmbedding (R := R) Φ) :=
  (contMDiff_subtype_val (I := I) (U := calibratedImage Φ hR)).comp
    (calibratedDiffeomorph Φ hR).contMDiff

omit [IsManifold I ∞ M] in
include hR in
theorem calibratedEmbedding_injective_derivative (x : standardizedDisk E R) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I (calibratedEmbedding Φ) x) := by
  let e := calibratedDiffeomorph Φ hR
  let U := calibratedImage Φ hR
  change Function.Injective (mfderiv 𝓘(ℝ, E) I ((Subtype.val : U → M) ∘ e) x)
  rw [mfderiv_comp x ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt
    (by simp))
    (e.contMDiff.mdifferentiableAt (by simp)), mfderiv_subtype_val (I := I) U]
  have h := (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  change Function.Injective (mfderiv 𝓘(ℝ, E) I e x)
  exact h

def calibratedPullbackMetric (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric 𝓘(ℝ, E) (standardizedDisk E R) :=
  g.pullback (calibratedEmbedding Φ) (calibratedEmbedding_smooth Φ hR)
    (calibratedEmbedding_injective_derivative Φ hR)

theorem calibratedPullbackMetric_gram (g : SmoothRiemannianMetric I M)
    (a : standardizedDisk E R) {z : Std E} (hz : z ∈ ball 0 R) (i j : Fin (Module.finrank ℝ E)) :
    gramOnEuclid (calibratedPullbackMetric Φ hR g) a i j z =
      pullbackMetricCoefficients g Φ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  gramOnEuclid_standardizedDisk_pullback g Φ (calibratedEmbedding Φ)
    (calibratedEmbedding_smooth Φ hR) (calibratedEmbedding_injective_derivative Φ hR)
    (fun _ => rfl) a hz i j

theorem calibratedPullbackMetric_eq [FiniteDimensional ℝ F] [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    calibratedPullbackMetric Φ hR g = Diffeomorph.pullbackMetricCross
      (g.restrictOpen (calibratedImage Φ hR)) (calibratedDiffeomorph Φ hR) := by
  let e := calibratedDiffeomorph Φ hR
  let U := calibratedImage Φ hR
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner]
  change g.inner (calibratedEmbedding Φ x)
    (mfderiv 𝓘(ℝ, E) I ((Subtype.val : U → M) ∘ e) x v)
    (mfderiv 𝓘(ℝ, E) I ((Subtype.val : U → M) ∘ e) x w) = _
  rw [mfderiv_comp x ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt
    (by simp)) (e.contMDiff.mdifferentiableAt (by simp)), mfderiv_subtype_val (I := I) U]
  rfl

end DifferentialGeometry
