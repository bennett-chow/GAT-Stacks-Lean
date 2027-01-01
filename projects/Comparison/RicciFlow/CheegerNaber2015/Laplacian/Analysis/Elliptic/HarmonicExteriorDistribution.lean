/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.HarmonicExteriorRegularization
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorRegularity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.SqrtDistribution

/-! Distributional lower bounds for the original harmonic differential wedge. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual original differential wedge has its Ricci/Hessian lower bound as
a distribution, with no exclusion of its rank-loss locus. -/
theorem neg_harmonic_exterior_norm_isLaplacianLEDistributionalOn
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a)) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g U (-κ)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    IsLaplacianLEDistributionalOn g (fun x => -q x)
      (fun x => (k : ℝ) * κ * q x +
        L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)) U := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let q : M → ℝ := fun x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖
  have hq0 (x : M) : 0 ≤ q x := by
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    exact norm_nonneg _
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => q x ^ 2) :=
    contMDiffOn_univ.mp (contMDiffOn_norm_exterior_mfderiv_sq g u isOpen_univ
      (fun a => (hu a).contMDiffOn))
  have hqsqrt : (fun x => Real.sqrt (q x ^ 2)) = q :=
    funext fun x => Real.sqrt_sq (hq0 x)
  have hqc : Continuous q := by rw [← hqsqrt]; exact he.continuous.sqrt
  have hH (a : Fin k) : Continuous (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ
      (hu a).contMDiffOn (mem_univ x)
  let b := fun x => (k : ℝ) * κ * q x +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  have hb : Continuous b := (continuous_const.mul hqc).add
    (continuous_const.mul (continuous_finsetSum _ (fun a _ => hH a)))
  have hbound (ε : ℝ) (hε : 0 < ε) (x : M) (hx : x ∈ U) :
      -b x ≤ laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + q y ^ 2)) x := by
    have hh := laplacian_regularized_harmonic_exterior_ge g u hu hU hharm hx
      hL0 hκ hε (hL x hx) (hRic x hx)
    simp_rw [norm_exterior_gradient_eq_norm_exterior_mfderiv g u] at hh
    simpa only [b, q, neg_add, neg_mul, sub_eq_add_neg] using hh
  have hw := neg_sqrt_isLaplacianLEDistributionalOn_of_regularized
    g he (fun x => sq_nonneg (q x)) hb hU hbound
  simpa only [Real.sqrt_sq (hq0 _)] using hw
end DifferentialGeometry
