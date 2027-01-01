/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.UniformHeatHessianBound
import RicciFlow.Geometry.Comparison.GradientVolumeFactor
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BoundedBochnerBallEnergy
import RicciFlow.Analysis.Integration.Measure.MovingCylinderLintegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Uniform actual heat Hessian control on an interior window -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform gradient bound on an earlier positive-time window gives a
uniform actual Hessian-square bound throughout the later window below the final
time. This form supplies a smooth frozen function at any interior reference slice. -/
theorem heat_hessian_square_bound_on_interior_window
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    {a b δ Λ κ θ B S G : ℝ} (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b))
    (hδ : 0 < δ) (hδb : a + δ ≤ b)
    (hΛ : 1 ≤ Λ) (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hS : 0 ≤ S) (hG : 0 ≤ G)
    (hRic : ricciBoundedBelowOn q univ (-κ))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    (hbound : ∀ t ∈ Icc (a + δ / 2) b, ∀ x, normGradSqFun (g t) (u t) x ≤ G)
    (hRm : ∀ t ∈ Icc a b, ∀ x,
      Real.sqrt (normSq0S (g t) x 4 (metricRm04At (g t) x)) ≤ B)
    (hlower : ∀ t ∈ Icc a b, ∀ x, ∀ w : TangentSpace I x,
      q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc a b, ∀ x, ∀ w : TangentSpace I x,
      (g t).inner x w w ≤ Λ * q.inner x w w)
    (hscalar : ∀ t ∈ Ioo a b, ∀ x, -S ≤ metricScalarAt (g t) x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x, |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico (a + δ) b, ∀ x,
      chartHessFrobeniusSq (g t) (u t) x ≤ C := by
  let r := Real.sqrt (δ / 64)
  let c := a + 3 * δ / 4
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hδ (by norm_num))
  have hr2 : 64 * r ^ 2 = δ := by
    dsimp only [r]
    rw [Real.sq_sqrt (by positivity : 0 ≤ δ / 64)]
    ring
  have hcb : c < b := by dsimp only [c]; linarith
  let C := heatHessianConstant (Module.finrank ℝ E) Λ κ θ B S r * G + 1
  have hcoef : 0 ≤ heatHessianConstant (Module.finrank ℝ E) Λ κ θ B S r :=
    (heatHessianConstant_pos (Module.finrank ℝ E) hΛ hS hr).le
  have hC : 0 < C := by dsimp only [C]; positivity
  have hinner (t : ℝ) (ht : t ∈ Ioo c b) (x : M) :
      chartHessFrobeniusSq (g t) (u t) x ≤ C := by
    have hat : a < t - 8 * r ^ 2 := by dsimp only [c] at ht; nlinarith [ht.1]
    have hsub : Icc (t - 8 * r ^ 2) t ⊆ Icc a b := by
      intro s hs
      exact ⟨hat.le.trans hs.1, hs.2.trans ht.2.le⟩
    have hsubG : Icc (t - 8 * r ^ 2) t ⊆ Icc (a + δ / 2) b := by
      intro s hs
      refine ⟨?_, hs.2.trans ht.2.le⟩
      dsimp only [c] at ht
      nlinarith [ht.1, hs.1]
    have hsubo : Ioo (t - 4 * r ^ 2) t ⊆ Ioo a b := by
      intro s hs
      exact ⟨by nlinarith [hs.1, sq_nonneg r], hs.2.trans ht.2⟩
    have hb := uniform_local_heat_hessian_bound q hc hn g hflow x hr hat ht.2
      hΛ hκ hθ hB hS hG hRic u (hu.mono (prod_mono_left Ioo_subset_Ioc_self)) heq
      (fun s hs y _ => hbound s (hsubG hs) y)
      (fun s hs y _ => hRm s (Ioo_subset_Icc_self (hsubo hs)) y)
      (fun s hs y _ => hlower s (hsub hs) y)
      (fun s hs y _ => hupper s (hsub hs) y)
      (fun s hs y _ => hscalar s ⟨hat.trans hs.1, hs.2.trans ht.2⟩ y)
      (fun s hs y _ => hvol s (hsubo hs) y)
    exact hb.trans (by dsimp only [C]; linarith)
  refine ⟨C, hC, ?_⟩
  intro t ht x
  exact hinner t ⟨by dsimp only [c]; linarith [ht.1], ht.2⟩ x

end RicciFlow.Analysis.Parabolic
