/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.DirichletWeightedHeat
import RicciFlow.Analysis.Parabolic.RegularExhaustionHeat
import RicciFlow.Analysis.Sobolev.RegularSublevelWeightedMultiplication
import DifferentialGeometry.Geometry.Operator.GradientPullback

/-!
# Weighted L2 bounds for the actual exhaustion heat evolution

The Dirichlet weighted bound is transported through the exact restriction and
zero-extension maps, then passed through strong exhaustion convergence. No
curvature, completeness, kernel bound, or alternate heat evolution is assumed.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
variable (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem sublevelAmbientHeat_weighted_norm_le (φ : C^∞⟮I, M; ℝ⟯)
    (hφ : MemLp (φ : M → ℝ) ∞ (riemannianVolumeMeasure I M g))
    {C t : ℝ} (ht : 0 ≤ t)
    (hgrad : ∀ x, normGradSqFun g φ x ≤ C * φ x ^ 2) (F : L2) :
    ‖hφ.mulLp (sublevelAmbientHeat I f a hf hreg g hD t F)‖ ≤
      Real.exp (C * t) * ‖hφ.mulLp F‖ := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let gs := sublevelMetric I g f a hf hreg
  let Z := sublevelL2ZeroExtend I f a hf hreg g
  let φs := sublevelSmoothScalarRestriction I f a hf hreg φ
  have hgs (x : SublevelSpace f a) :
      gs.inner x (gradientFun gs φs x) (gradientFun gs φs x) ≤ C * φs x ^ 2 := by
    change normGradSqFun gs (φ ∘ (Subtype.val : SublevelSpace f a → M)) x ≤ C * φ x.1 ^ 2
    rw [normGradSqFun_eq_of_pullback_inner gs g (Subtype.val : SublevelSpace f a → M) x
      ((contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg).mdifferentiable (by simp) x)
      (sublevelMetric_inner I g f a hf hreg x)
      (mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hreg x).surjective φ
      (φ.contMDiff.mdifferentiable (by simp) x.1)]
    exact hgrad x.1
  change ‖hφ.mulLp (Z (dirichletHeatSemigroup gs t (Z.toContinuousLinearMap.adjoint F)))‖ ≤ _
  rw [sublevelL2ZeroExtend_smoothMul I f a hf hreg g hD φ hφ, Z.norm_map]
  have hb := dirichlet_weighted_heat_norm_le gs φs (Z.toContinuousLinearMap.adjoint F) ht hgs
  have hres := sublevelL2ZeroExtend_adjoint_smoothMul I f a hf hreg g hD φ hφ F
  change Z.toContinuousLinearMap.adjoint (hφ.mulLp F) =
    smoothMulLp gs φs (Z.toContinuousLinearMap.adjoint F) at hres
  rw [← hres] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hZ : ‖Z.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact Z.norm_toContinuousLinearMap_le
  simpa only [one_mul] using Z.toContinuousLinearMap.adjoint.le_of_opNorm_le hZ (hφ.mulLp F)

omit f a hf hreg hD in
theorem regularExhaustionHeat_weighted_norm_le (φ : C^∞⟮I, M; ℝ⟯)
    (hφ : MemLp (φ : M → ℝ) ∞ (riemannianVolumeMeasure I M g))
    {C t : ℝ} (ht : 0 < t)
    (hgrad : ∀ x, normGradSqFun g φ x ≤ C * φ x ^ 2) (F : L2) :
    ‖hφ.mulLp (regularExhaustionHeat I g t ht F)‖ ≤
      Real.exp (C * t) * ‖hφ.mulLp F‖ := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  have hlim := (hφ.mulLp.continuous.tendsto (regularExhaustionHeat I g t ht F)).comp
    (tendsto_regularExhaustionHeat I g D t ht F)
  exact le_of_tendsto hlim.norm (Eventually.of_forall fun n =>
    sublevelAmbientHeat_weighted_norm_le I (D.function n) (D.level n) (D.smooth n)
      (D.regular n) g (D.compact n) φ hφ ht.le hgrad F)
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
