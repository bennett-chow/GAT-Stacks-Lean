/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreLocalGaussianBound
import RicciFlow.Analysis.Heat.Evolving.CoreSobolevBound

/-! # Retained Gaussian bounds from original local Sobolev geometry -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All local Sobolev and Ricci inputs are imposed on the original manifold.
The actual same-core geometry transports them to the cap and gives the retained
kernel Gaussian bound, with no independent cap Sobolev or curvature premise. -/
theorem ClosedKernelCore.gaussian_bound_of_original_local_sobolev
    (A : ClosedKernelCore.{u} J g a b L C)
    (j : A.N → M × ℝ) (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j)
    (c : ℝ) (hgraph : ∀ x : A.source, j (A.core x).val = (x.val, c))
    (hinduced : ∀ v, A.metric v = immersionInducedMetric
      ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ : ℝ) {s t r Λ S H₀ κ : ℝ} (x y : A.source)
    (n : ℕ) (hn : 2 < n) (hdim : 2 ≤ Module.finrank ℝ F)
    (hΛ : 1 ≤ Λ) (hC : 0 ≤ C) (hS : 0 ≤ S) (hκ : 0 ≤ κ)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (horizon : t - s ≤ H₀)
    (hradius : 4 * r = Real.sqrt (t - s))
    (hxball : riemannianBallOf (g σ) x.val (Real.sqrt (t - s)) ⊆ A.source)
    (hyball : riemannianBallOf (g σ) y.val (Real.sqrt (t - s)) ⊆ A.source)
    (hsob : ∀ o ∈ ({x.val, y.val} : Set M),
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf (g σ) o (2 * r) →
      (∫ z, |f z| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))
        ∂riemannianVolumeMeasure I M (g σ)) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M (g σ)).real
          (riemannianBallOf (g σ) o r)) ^ (2 / (n : ℝ))) *
        ((∫ z, (g σ).inner z (gradientFun (g σ) f z)
          (gradientFun (g σ) f z) ∂riemannianVolumeMeasure I M (g σ)) +
          (r ^ 2)⁻¹ * ∫ z, f z ^ 2 ∂riemannianVolumeMeasure I M (g σ)))
    (hlower : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace J z,
      (A.metric σ).inner z w w ≤ Λ * (A.metric v).inner z w w)
    (hupper : ∀ v ∈ Icc s t, ∀ z, ∀ w : TangentSpace J z,
      (A.metric v).inner z w w ≤ Λ * (A.metric σ).inner z w w)
    (hRic : ∀ o ∈ ({x.val, y.val} : Set M),
      ricciBoundedBelowOn (g σ) (riemannianBallOf (g σ) o (4 * r)) (-κ)) :
    A.pullbackKernel x.val t y.val s ≤
      uniformGaussianConstant n (Module.finrank ℝ F) Λ C S κ H₀ /
        Real.sqrt
          ((riemannianVolumeMeasure I M (g σ)).real
            (riemannianBallOf (g σ) x.val (Real.sqrt (t - s))) *
          (riemannianVolumeMeasure I M (g σ)).real
            (riemannianBallOf (g σ) y.val (Real.sqrt (t - s)))) *
        Real.exp (-(riemannianEDistOf (g σ) x.val y.val).toReal ^ 2 /
          (8 * Λ * (t - s))) := by
  have hr : 0 < r := by
    have hsqrt := Real.sqrt_pos.mpr (sub_pos.mpr hst)
    linarith only [hradius, hsqrt]
  apply A.local_gaussian_bound_on_original_geometry j hj c hgraph hinduced σ x y
    n hn hdim hΛ hC hS hκ has hst htb horizon hradius hxball hyball
  · intro o ho
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using ho :
      o = (A.core x).val ∨ o = (A.core y).val) with rfl | rfl
    · apply A.sobolev_bound_on_reference_ball j hj c hgraph hinduced σ x hr.le n hn
      · exact (riemannianBallOf_mono (g σ) x.val
          (by linarith : 2 * r ≤ Real.sqrt (t - s))).trans hxball
      · exact hsob x.val (by simp)
    · apply A.sobolev_bound_on_reference_ball j hj c hgraph hinduced σ y hr.le n hn
      · exact (riemannianBallOf_mono (g σ) y.val
          (by linarith : 2 * r ≤ Real.sqrt (t - s))).trans hyball
      · exact hsob y.val (by simp)
  · exact hlower
  · exact hupper
  · exact hRic

end RicciFlow.Analysis.Heat.Evolving
