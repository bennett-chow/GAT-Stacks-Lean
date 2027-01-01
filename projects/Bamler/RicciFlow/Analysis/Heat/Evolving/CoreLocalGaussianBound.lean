/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreGaussianTransfer
import RicciFlow.Geometry.Metric.CoreRicciLower
import RicciFlow.Analysis.Parabolic.Kernel.UniformLocalSobolevGaussian

/-! # A retained core needs local cap geometry only at its two observation points -/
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

/-- The checked local mean-value and Davies argument gives the actual original
Gaussian bound on a retained core. Sobolev and Ricci inputs are required only
at the two observation balls. The Ricci bound is transported from the original
metric; no global cap curvature bound is assumed. -/
theorem ClosedKernelCore.local_gaussian_bound_on_original_geometry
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
    (hsob : ∀ o ∈ ({(A.core x).val, (A.core y).val} : Set A.N),
      ∀ f : A.N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf (A.metric σ) o (2 * r) →
      (∫ z, |f z| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))
        ∂riemannianVolumeMeasure J A.N (A.metric σ)) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure J A.N (A.metric σ)).real
          (riemannianBallOf (A.metric σ) o r)) ^ (2 / (n : ℝ))) *
        ((∫ z, (A.metric σ).inner z (gradientFun (A.metric σ) f z)
          (gradientFun (A.metric σ) f z) ∂riemannianVolumeMeasure J A.N (A.metric σ)) +
          (r ^ 2)⁻¹ * ∫ z, f z ^ 2 ∂riemannianVolumeMeasure J A.N (A.metric σ)))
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
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hH : 0 ≤ H₀ := hτ.le.trans horizon
  have hvol (v : ℝ) (hv : v ∈ Ioo s t) (z : A.N) :
      |(1 / 2) * traceTimeDerivMetric J A.metric v z| ≤ C := by
    rw [← volumeRateWithin_eq_half_traceTimeDerivMetric A.metric
      ⟨has.trans_lt hv.1, hv.2.trans_le htb⟩ z]
    exact A.volumeRateBound v ⟨has.trans hv.1.le, hv.2.le.trans htb⟩ z
  have hRicCap : ∀ o ∈ ({(A.core x).val, (A.core y).val} : Set A.N),
      ricciBoundedBelowOn (A.metric σ) (riemannianBallOf (A.metric σ) o (4 * r)) (-κ) := by
    intro o ho
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using ho :
      o = (A.core x).val ∨ o = (A.core y).val) with rfl | rfl
    · apply ricci_lower_on_core_ball (g σ) (A.metric σ) A.source A.target A.core
        (A.pullback σ) x
        (A.reference_ball_geometry j hj c hgraph hinduced σ x
          (by rwa [hradius])).1
      exact hRic x.val (by simp)
    · apply ricci_lower_on_core_ball (g σ) (A.metric σ) A.source A.target A.core
        (A.pullback σ) y
        (A.reference_ball_geometry j hj c hgraph hinduced σ y
          (by rwa [hradius])).1
      exact hRic y.val (by simp)
  have hh := kernel_gaussian_parabolic_scale A.isKernel A.locallySmooth (A.metric σ)
    n hn (A.core x).val (A.core y).val horizon hΛ hC hS has hst htb hsob
    hlower hupper hvol hdim hκ hRicCap hradius
  apply A.gaussian_bound_on_original_geometry j hj c hgraph hinduced σ s t x y
    (uniformGaussianConstant_pos n _ hΛpos hdim hκ hH).le
    (by positivity : 0 < 8 * Λ * (t - s)) hxball hyball
  convert hh using 1
  unfold uniformGaussianConstant
  rw [Real.exp_sub]
  rw [div_eq_mul_inv (Real.exp _) (Real.exp _), ← Real.exp_neg]
  ring_nf

end RicciFlow.Analysis.Heat.Evolving
