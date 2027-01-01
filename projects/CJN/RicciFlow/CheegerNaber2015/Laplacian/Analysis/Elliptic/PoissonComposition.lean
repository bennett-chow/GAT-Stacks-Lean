/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PoissonGradient
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LogHarmonic
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension

/-! Local Cheng--Yau estimates for positive and bounded Poisson functions. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- Composing a bounded actual Poisson solution with a smooth scalar profile
produces both gradient and absolute Laplacian bounds from dimension and scale. -/
theorem gradient_laplacian_comp_bounds_of_bounded_poisson
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q δ : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    {k : M → ℝ} (hk : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k (riemannianBallOf g o (4 * R)))
    (hbound : ∀ x ∈ riemannianBallOf g o (4 * R), k x ∈ Icc (0 : ℝ) 1)
    (hPoisson : ∀ x ∈ riemannianBallOf g o (4 * R),
      laplacian (LeviCivita g) g k x = δ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (4 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {y : M} (hy : y ∈ riemannianClosedBallOf g o R)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {A B : ℝ}
    (hA : |deriv ψ (k y)| ≤ A) (hB : |deriv (deriv ψ) (k y)| ≤ B) :
    let G := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2)
    normGradSqFun g (fun x => ψ (k x)) y ≤ A ^ 2 * G ∧
      |laplacian (LeviCivita g) g (fun x => ψ (k x)) y| ≤ A * δ + B * G := by
  let G := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2)
  dsimp only
  change _ ≤ A ^ 2 * G ∧ _ ≤ A * δ + B * G
  have hE := normGradSq_le_chengYau_of_bounded_poisson g hg o hR hq hδ hk hbound hPoisson hRic hy
  have hE0 := normGradSqFun_nonneg g k y
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hyU : y ∈ riemannianBallOf g o (4 * R) :=
    hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 4 * R by positivity)).mpr
      (by linarith))
  have hU : IsOpen (riemannianBallOf g o (4 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hky := hk.contMDiffAt (hU.mem_nhds hyU)
  have hknear : ∀ᶠ z in 𝓝 y, MDifferentiableAt I 𝓘(ℝ, ℝ) k z := by
    filter_upwards [hU.mem_nhds hyU] with z hz
    exact (hk.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hψd := hψ.differentiable (by simp)
  have hψdd : Differentiable ℝ (deriv ψ) :=
    ((hψ.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable (by simp)
  constructor
  · have hgrad := gradientFun_comp g (hψd (k y)) (hky.mdifferentiableAt (by simp))
    simp only [gradient_eq_gradFun] at hgrad
    rw [normGradSqFun_def, hgrad, SmoothRiemannianMetric.metric_inner_smul_self]
    change deriv ψ (k y) ^ 2 * normGradSqFun g k y ≤ _
    have hs : deriv ψ (k y) ^ 2 ≤ A ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA0).mpr hA
    exact (mul_le_mul_of_nonneg_right hs hE0).trans
      (mul_le_mul_of_nonneg_left hE (sq_nonneg A))
  · rw [laplacian_comp_of_eventually_differentiable (LeviCivita g) g
      (Eventually.of_forall hψd) (hψdd (k y)) hknear
      ((gradientFun_contMDiffAt g hky).mdifferentiableAt (by simp)), hPoisson y hyU]
    change |deriv ψ (k y) * δ + deriv (deriv ψ) (k y) * normGradSqFun g k y| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_nonneg hE0]
    exact add_le_add (mul_le_mul_of_nonneg_right hA hδ)
      (mul_le_mul hB hE hE0 hB0)

end DifferentialGeometry
