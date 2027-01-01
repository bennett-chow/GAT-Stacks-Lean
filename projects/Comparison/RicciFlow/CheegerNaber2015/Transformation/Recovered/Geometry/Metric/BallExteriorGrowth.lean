/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Normed.Ring.ScaleGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientComparison
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientBounds
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientComparison
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Growth of the actual exterior product of the differentials.
Source: CN15 published Section 3.2, Claim 1, (3.54). -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory Set
open Geometry.Operator Geometry.Riemannian.VolumeComparison Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual exterior product of the differentials inherits power growth,
using the Hilbert norm of the Riemannian cotangent space. -/
theorem norm_exterior_mfderiv_le_rpow_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a R₀ ρ ε : ℝ}
    (ha : 0 ≤ a) (hRρ : R₀ < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R₀) (-a / R₀ ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u i) (riemannianBallOf g p ρ))
    (hε : 0 ≤ ε) (hsmall : (k : ℝ) * (doublingConstant (Module.finrank ℝ E) a * ε) ≤ 1 / 2)
    (A : ℝ → Matrix (Fin k) (Fin k) ℝ) (hA₂ : A 2 = 1)
    (hAt : ∀ r ∈ Icc (2 : ℝ) R₀, (A r).IsLowerTriangular)
    (hAp : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i, 0 < A r i i)
    (hA : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ b, A r i b * u b y) x)
      (gradFun g (fun y => ∑ b, A r j b * u b y) x) - if i = j then 1 else 0|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε)
    (hgrad : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ x ∈ riemannianBallOf g p r, ∀ j,
      Real.sqrt (g.inner x (gradFun g (fun y => ∑ b, A r j b * u b y) x)
        (gradFun g (fun y => ∑ b, A r j b * u b y) x)) ≤ 1 + ε)
    {r : ℝ} (hr : r ∈ Icc (2 : ℝ) R₀) {x : M} (hx : x ∈ riemannianBallOf g p r)
    :
    let β := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
      (doublingConstant (Module.finrank ℝ E) a * ε) / Real.log 2
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    let du : Fin k → TangentSpace I x →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ, ℝ) (u i) x
    ‖exteriorPower.ιMulti ℝ k du‖ ≤ (1 + ε) ^ k * r ^ ((k : ℝ) * β) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  let β := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
    (doublingConstant (Module.finrank ℝ E) a * ε) / Real.log 2
  have hgrad' (i : Fin k) :
      Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤ (1 + ε) * r ^ β :=
    sqrt_inner_gradFun_le_rpow_of_ricci_lower g hg p hn ha hRρ hRic u hu hε hsmall
      A hA₂ hAt hAp hA hgrad hr hx i
  calc
    _ ≤ ∏ i, Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) :=
      norm_exterior_mfderiv_le_prod_sqrt_inner_gradFun g u x
    _ ≤ ∏ _i : Fin k, (1 + ε) * r ^ β :=
      Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) (fun i _ => hgrad' i)
    _ = (1 + ε) ^ k * r ^ ((k : ℝ) * β) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hr.1] : 0 ≤ r), mul_comm]
end DifferentialGeometry
