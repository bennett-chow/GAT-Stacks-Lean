/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ExpandingSplitting
import RicciFlow.CheegerNaber2015.Laplacian.AllPrefixScale
import RicciFlow.CheegerNaber2015.Splitting.SingularScale
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The geometric singular scale on the expanding observation domains

The half harmonicity ball has compact closure in the complete original manifold.
Every prefix Laplacian therefore exists there. Its positive-degree scale is
Definition 1.30, and adjoining degree zero preserves that scale.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ} {k : ℕ}
  {v : ∀ i, Fin k → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ} {η : ℝ}

/-- The closure of the half harmonicity ball lies in the open harmonicity domain. -/
theorem IsExpandingSplittingFamily.harmonic_near_cap
    (h : IsExpandingSplittingFamily g o scale v B η) (i : ℕ) :
    IsSmoothHarmonicMapNear (g i) (v i)
      (closure (riemannianBallOf (g i) (o i) (1 / (2 * scale i)))) := by
  let R := 1 / (2 * scale i)
  have hlt : R < (scale i)⁻¹ := by
    have he : R = (scale i)⁻¹ / 2 := by dsimp [R]; field_simp
    rw [he]
    linarith [inv_pos.mpr (h.scale_pos i)]
  have hsub : riemannianBallOf (g i) (o i) R ⊆ riemannianClosedBallOf (g i) (o i) R :=
    fun y hy => (show riemannianEDistOf (g i) (o i) y < ENNReal.ofReal R from hy).le
  refine ⟨riemannianBallOf (g i) (o i) (scale i)⁻¹,
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const, ?_, h.smooth i,
    h.harmonic i⟩
  apply (closure_minimal hsub (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)).trans
  intro y hy
  exact (show riemannianEDistOf (g i) (o i) y ≤ ENNReal.ofReal R from hy).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr (h.scale_pos i))).mpr hlt)

variable [∀ i, T2Space (TangentBundle I (M i))] [NeZero (Module.finrank ℝ E)]

/-- Definition 1.30 for the original map on its half harmonicity ball. -/
def IsExpandingSplittingFamily.singularScale (h : IsExpandingSplittingFamily g o scale v B η)
    (i : ℕ) (δ : ℝ) : ℝ := harmonicMapSingularScale (g i) (v i) (o i) δ
  (1 / (2 * scale i)) ((h.complete i).isCompact_closure_ball (o i) _) (h.harmonic_near_cap i)

/-- On an expanding family, the geometric scale inequality provides simultaneous
finite signed representatives and exactly the all-prefix variation inequality used
in the wedge argument. -/
theorem IsExpandingSplittingFamily.exists_prefix_laplacians_of_scale_le
    (h : IsExpandingSplittingFamily g o scale v B η) (i : ℕ) {δ s : ℝ}
    (hle : h.singularScale i δ ≤ s) :
    let : MeasurableSpace (M i) := borel (M i)
    let cap := 1 / (2 * scale i)
    let w := prefixDifferentialWedgeNorm (g i) (v i)
    ∃ σ : Fin (k + 1) → SignedMeasure (M i),
      (∀ ℓ, IsFiniteMeasure (σ ℓ).variation ∧
        IsLaplacianMeasureOn (g i) (w ℓ) (riemannianBallOf (g i) (o i) cap) (σ ℓ)) ∧
      variationSingularScale (riemannianBallOf (g i) (o i)) (fun ℓ => (σ ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
          (fun y => ENNReal.ofReal (w ℓ y))) δ cap ≤ s := by
  let : MeasurableSpace (M i) := borel (M i)
  dsimp only
  let cap := 1 / (2 * scale i)
  let U := riemannianBallOf (g i) (o i) cap
  let w := prefixDifferentialWedgeNorm (g i) (v i)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist _ _) continuous_const
  have hc := (h.complete i).isCompact_closure_ball (o i) cap
  have hex ℓ := (h.harmonic_near_cap i).exists_prefixLaplacian hU hc ℓ
  let σ ℓ := (hex ℓ).choose
  have ht (ℓ : Fin (k + 1)) : IsLaplacianMeasureOn (g i) (w ℓ) U (σ ℓ) :=
    (hex ℓ).choose_spec
  refine ⟨σ, fun ℓ => ⟨?_, ht ℓ⟩, ?_⟩
  · rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  · have he := harmonicMapSingularScale_eq_of_all_prefix_tests (g i) (v i) (o i) δ cap
      hc (h.harmonic_near_cap i) σ (fun ℓ => (ht ℓ).test)
    exact he.ge.trans hle

end DifferentialGeometry
