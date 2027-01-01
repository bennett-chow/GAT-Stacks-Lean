/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixOperators
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorBounds
import RicciFlow.Geometry.Manifold.FiniteScalarModelCurve

/-!
# The genuine residual and generator retain the original model

The differential residual and its earlier-volume integral are the actual
original operators. Linear model changes preserve both, with the spatial
C2 hypotheses proved from the retained normal construction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual original residual operator, with the potential subtracted
from the spatial generator and added once in the heat operator. -/
def intrinsicResidualOperator (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (s t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∫ y, coefficientHeatOperator g Q (intrinsicNormalParametrix g ψ D ρ N s) (t, y, x) * f y
    ∂riemannianVolumeMeasure (I := I) (M := M) (g s)

omit [CompactSpace M] in
/-- A finite C2 input has exactly the same canonical generator in both models. -/
theorem laplacianSubPotential_modelChange (e : E ≃L[ℝ] F)
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    laplacianSubPotential (modelChangeMetric e g) Q f = laplacianSubPotential g Q f := by
  funext x
  exact congrArg (fun a => a - Q x * f x) (modelChangeMetric_laplacian e g (hf x))

/-- The retained actual residual integral equals the original-model
residual integral at every positive gap; the same earlier measure is used. -/
theorem normalResidualOperator_modelChange (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N : ℕ) {s t : ℝ} (ht : t ∈ O) (hst : s < t) (f : M → ℝ) :
    normalResidualOperator (fun r => modelChangeMetric e (g r)) Q
      d.coefficients d.domain d.radius N s t f =
      intrinsicResidualOperator g Q d.coefficients d.domain d.radius N s t f := by
  let J := I.transContinuousLinearEquiv e
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  funext x
  unfold normalResidualOperator intrinsicResidualOperator
  rw [modelChangeMetric_volume]
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  have hs := (d.parametrix_pointwise_generator b (fun r => modelChangeMetric e (g r))
    Q N s y hO ht hst).1
  have hsI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ le_rfl).mpr hs
  simp_rw [normalParametrix_modelChange] at hsI
  unfold coefficientHeatOperator
  simp_rw [normalParametrix_modelChange]
  rw [modelChangeMetric_laplacian e (g t) ((hsI.of_le (by simp)) x)]

/-- The full time-generator expression retains the original metric,
potential, finite normal integral and differential residual exactly. -/
theorem normalGenerator_modelChange (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N : ℕ) {s t : ℝ} (ht : t ∈ O) (hst : s < t) (f : M → ℝ) (hf : Continuous f) :
    laplacianSubPotential (modelChangeMetric e (g t)) (Q t)
      (normalParametrixOperator (fun r => modelChangeMetric e (g r))
        d.coefficients d.domain d.radius N s t f) +
      normalResidualOperator (fun r => modelChangeMetric e (g r)) Q
        d.coefficients d.domain d.radius N s t f =
      laplacianSubPotential (g t) (Q t)
        (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f) +
        intrinsicResidualOperator g Q d.coefficients d.domain d.radius N s t f := by
  have hU2 : ContMDiff I 𝓘(ℝ, ℝ) 2
      (normalParametrixOperator (fun r => modelChangeMetric e (g r))
        d.coefficients d.domain d.radius N s t f) :=
    original_time_slice_contMDiff (I := I) e 2 (T := O ∩ Ioi s)
      (f := fun r => normalParametrixOperator (fun u => modelChangeMetric e (g u))
        d.coefficients d.domain d.radius N s r f)
      ((d.contMDiffOn_operator_fixed_earlier b _ Q hO N s f hf).of_le
        (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by simp)) (show t ∈ O ∩ Ioi s from ⟨ht, hst⟩)
  rw [laplacianSubPotential_modelChange e (g t) (Q t) hU2,
    normalParametrixOperator_modelChange, normalResidualOperator_modelChange e b g Q hO d N ht hst]

end HeatParametrix
