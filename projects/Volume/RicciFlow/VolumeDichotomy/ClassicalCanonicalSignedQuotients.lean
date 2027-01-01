/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalCanonicalSignedGeometry
import RicciFlow.VolumeDichotomy.HighPowerQuotients

/-! # Canonical scalar quotient inputs to the scalar-base and signed estimates -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)

include W hdim hzero κ hcompare h17 hmin hexclude

/-- All normalized curvature jets are uniformly bounded on the original
scalar-scale end, with constants before every adapted frame and jet order. -/
theorem CandidateCanonicalLimitWitness.signed_uniform_normalized_curvature_jets :
    ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
      ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center),
        ∀ j, curvDerivNorm j (scaleMetric _ v.scalar_pos g) v.center ≤ Cj j := by
  obtain ⟨_, F, ρ, _, C, Cj, _, hF, hρ, _, _, hCj, _, h⟩ :=
    W.curvature_at_scalar_scale_of_closed_regularity hdim hzero κ hcompare h17 hmin hexclude
  refine ⟨Cj, hCj, ?_⟩
  obtain ⟨hf, hq⟩ := (tendsto_scalarScaleEnd_iff (z := id)
    (f := fun v : ScalarSectionalFrame g f => f v.center)
    (S := fun v => metricScalarAt g v.center)).mp tendsto_id
  filter_upwards [hf.eventually_ge_atTop F, hq.eventually (gt_mem_nhds hρ)] with v hv hr
  change F ≤ f v.center at hv
  change metricScalarAt g v.center / f v.center < ρ at hr
  have h₀ := h 0 v.center zero_lt_one
  have href : canonicalReferencePoint hn 0 v.center = v.center := by
    rw [canonicalReferencePoint, canonicalFlowParameter_zero, canonicalFlowMap_zero]
    rfl
  rw [href] at h₀
  have hpt := h₀ hv ((div_lt_iff₀ (hF.trans_le hv)).mp hr).le
  have hjet := scaled_curvature_bounds_of_canonical hn v.scalar_pos
    (s := 0) v.scalar_pos v.center Cj C (by simpa only [zero_div] using hpt.2.2.1)
    (by simpa only [zero_div] using hpt.2.2.2)
  simpa [localSignScaledMetric, scalarCanonicalMetric, canonicalMetricFamily_zero,
    metricScalarAt_scaleMetric, v.scalar_pos.ne'] using hjet.1

/-- The actual scalar Laplacian, gradient and Ricci reaction ratios are
uniformly bounded on every original low-ratio adapted frame. -/
theorem CandidateCanonicalLimitWitness.signed_uniform_scalar_quotient_bounds :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center),
        |scalarLaplacianRatio g v.center| ≤ B ∧ |scalarGradientRatio g v.center| ≤ B ∧
          |scalarRicciRatio g v.center| ≤ B := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨C, hC, hj⟩ := W.signed_uniform_normalized_curvature_jets hdim hzero κ
    hcompare h17 hmin hexclude
  let d := (Module.finrank ℝ E : ℝ)
  let B := 1 + d^6*C 2 + d^6*(C 1)^2 + 2*d^4*(C 0)^2
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hp (j : ℕ) := (hC j).le
  have h₂pos := hC 2
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hj] with v hv
  let x := v.center
  let S := metricScalarAt g x
  let G := scaleMetric S v.scalar_pos g
  have hS : 0 < S := v.scalar_pos
  have hLap := abs_scalarLaplacian_le_curvDerivNorm g x
  have h₂ : curvDerivNorm 2 g x / S^2 ≤ C 2 := by
    simpa [G, S, x, curvDerivNorm_scaleMetric, Real.sq_sqrt v.scalar_pos.le, sq] using hv 2
  have hGrad := scalarGradientRatio_le_normalized_curvDerivNorm_sq g x hS
  have hj₁ : S^(-(3/2:ℝ))*curvDerivNorm 1 g x = curvDerivNorm 1 G x := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_neg hS.le,
      Real.rpow_add hS, Real.rpow_one, ← Real.sqrt_eq_rpow, curvDerivNorm_scaleMetric, pow_one,
      div_eq_inv_mul]
  have hRic : normSq0S g x 2 (metricRicciAt g x) / S^2 = normSq0S G x 2 (metricRicciAt G x) := by
    rw [metricRicciAt_scaleMetric, normSq0S_scale]
    simp [div_eq_inv_mul]
  have hRic' : normSq0S G x 2 (metricRicciAt G x) ≤
      (Module.finrank ℝ E : ℝ)^4 * curvDerivNorm 0 G x ^ 2 := by
    let sol := SolutionOn.const G scalarScaleTimeInterval
    have h := ricTower_normSq_le sol 0 0 x
    have hr := curvNormSq_eq sol 0 0 x
    have hn : 0 ≤ curvDerivNormSq 0 G x := normSq0S_nonneg _ _ _ _
    rw [curvDerivNorm, Real.sq_sqrt hn]
    change _ ≤ _ * curvDerivNormSq 0 (sol.base.metric 0) x
    rw [hr]
    exact h
  have hsquare (j : ℕ) : curvDerivNorm j G x ^ 2 ≤ C j ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (hv j) 2
  have hgrad₀ : 0 ≤ scalarGradientRatio g x :=
    div_nonneg (normGradSqFun_nonneg _ _ _) (pow_nonneg hS.le _)
  have hric₀ : 0 ≤ scalarRicciRatio g x := by
    apply mul_nonneg (by norm_num)
    exact div_nonneg (normSq0S_nonneg _ _ _ _) (sq_nonneg _)
  have hL := div_le_div_of_nonneg_right hLap (sq_nonneg S)
  change |laplacian (LeviCivita g) g (metricScalarAt g) x| / S^2 ≤
    d^6 * curvDerivNorm 2 g x / S^2 at hL
  rw [mul_div_assoc] at hL
  change _ ∧ |scalarGradientRatio g x| ≤ B ∧ |scalarRicciRatio g x| ≤ B
  rw [abs_of_nonneg hgrad₀, abs_of_nonneg hric₀]
  change _ ∧ _ ∧ 2 * (_ / S^2) ≤ B
  rw [hRic]
  change _ ≤ d^6 * (S^(-(3/2:ℝ))*curvDerivNorm 1 g x)^2 at hGrad
  rw [hj₁] at hGrad
  have hb₀ := mul_nonneg (pow_nonneg hd 4) (sq_nonneg (C 0))
  have hb₁ := mul_nonneg (pow_nonneg hd 6) (sq_nonneg (C 1))
  have hb₂ := mul_nonneg (pow_nonneg hd 6) (hp 2)
  constructor
  · rw [scalarLaplacianRatio, abs_div, abs_of_nonneg (sq_nonneg (metricScalarAt g v.center))]
    exact (hL.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans
      (by dsimp [B]; linarith only [hb₀, hb₁])
  · dsimp only [B]
    constructor
    · exact (hGrad.trans (mul_le_mul_of_nonneg_left (hsquare 1) (by positivity))).trans
        (by linarith only [hb₀, hb₂])
    · change _ ≤ d^4 * _ at hRic'
      nlinarith only [hRic'.trans (mul_le_mul_of_nonneg_left (hsquare 0) (pow_nonneg hd 4)),
        mul_nonneg (pow_nonneg hd 6) (hp 2), mul_nonneg (pow_nonneg hd 6) (sq_nonneg (C 1))]

end RicciFlow.VolumeDichotomy
