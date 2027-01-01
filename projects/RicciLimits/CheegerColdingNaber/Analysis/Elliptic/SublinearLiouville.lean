/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.ChengYau
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-! Smooth sublinear Liouville from the actual local Cheng--Yau estimate. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- A smooth harmonic function on a complete connected nonnegative-Ricci manifold
is constant if its actual ballwise sup bounds grow sublinearly along an exhaustion. -/
theorem eq_of_harmonic_sublinear_ball_growth
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g Set.univ 0)
    (R A : ℕ → ℝ) (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop)
    (hsub : Tendsto (fun i => A i / R i) atTop (𝓝 0))
    (hbound : ∀ i, ∀ x ∈ riemannianBallOf g o (4 * R i), |u x| ≤ A i) :
    ∀ x y, u x = u y := by
  have hinv : Tendsto (fun i => (R i)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hRtop
  have hzero (y : M) : normGradSqFun g u y = 0 := by
    let C := chengYauEnergyConstant (Module.finrank ℝ E)
    have hlim : Tendsto (fun i => C * (A i / R i + (1 + u y) * (R i)⁻¹) ^ 2)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((hsub.add (hinv.const_mul (1 + u y))).pow 2).const_mul C
    have hineq : ∀ᶠ i in atTop, normGradSqFun g u y ≤
        C * (A i / R i + (1 + u y) * (R i)⁻¹) ^ 2 := by
      filter_upwards [hRtop.eventually_gt_atTop (riemannianEDistOf g o y).toReal] with i hi
      have hy : y ∈ riemannianClosedBallOf g o (R i) := by
        change riemannianEDistOf g o y ≤ ENNReal.ofReal (R i)
        rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g o y)]
        exact ENNReal.ofReal_le_ofReal hi.le
      let v := fun z => A i + 1 + u z
      have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := contMDiff_const.add hu
      have hpos : ∀ z ∈ riemannianBallOf g o (4 * R i), 0 < v z := by
        intro z hz
        have hh := hbound i z hz
        have hh' := neg_abs_le (u z)
        dsimp only [v]
        linarith
      have hvharm (z : M) : laplacian (LeviCivita g) g v z = 0 := by
        rw [laplacian_add_const (LeviCivita g) g (A i + 1)
          (Eventually.of_forall (hu.mdifferentiable (by simp)))
          ((gradientFun_contMDiffAt g hu.contMDiffAt).mdifferentiableAt (by simp))]
        exact hharm z
      have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (4 * R i))
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(0 : ℝ) ^ 2)) := by
        intro z _ w
        simpa only [zero_pow (by decide : 2 ≠ 0), neg_zero, mul_zero] using hRic z (mem_univ z) w
      have hb := normGradSq_le_chengYau_of_positive_harmonic g hg o (hR i) (q := 0)
        le_rfl hv.contMDiffOn hpos (fun z _ => hvharm z) hRic' hy
      have hgrad : gradientFun g v y = gradientFun g u y := by
        rw [gradientFun_add g mdifferentiableAt_const (hu.mdifferentiable (by simp) y),
          gradientFun_const, zero_add]
      have henergy : normGradSqFun g v y = normGradSqFun g u y := by
        simp only [normGradSqFun_def, ← gradient_eq_gradFun, hgrad]
      rw [henergy] at hb
      apply hb.trans_eq
      dsimp only [v, C]
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, div_eq_mul_inv]
      ring
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hineq) (normGradSqFun_nonneg g u y)
  have hlocal := isLocallyConstant_of_mfderiv_eq_zero (hu.mdifferentiable (by simp))
    (fun y => (normGradSqFun_eq_zero_iff.mp (hzero y)))
  exact hlocal.apply_eq_of_preconnectedSpace

/-- Yau's smooth positive-harmonic Liouville theorem, without compactness or
noncompactness as an extra hypothesis. -/
theorem eq_of_positive_harmonic_nonnegative_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g Set.univ 0) :
    ∀ x y, u x = u y := by
  have hzero (y : M) : normGradSqFun g u y = 0 := by
    have hlim : Tendsto (fun R : ℝ => chengYauEnergyConstant (Module.finrank ℝ E) *
        (R⁻¹ ^ 2) * u y ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
        (((tendsto_inv_atTop_zero : Tendsto (Inv.inv : ℝ → ℝ) atTop (𝓝 0)).pow 2).const_mul
          (chengYauEnergyConstant (Module.finrank ℝ E))).mul_const (u y ^ 2)
    have hb : ∀ᶠ R : ℝ in atTop, normGradSqFun g u y ≤
        chengYauEnergyConstant (Module.finrank ℝ E) * R⁻¹ ^ 2 * u y ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hy : y ∈ riemannianClosedBallOf g y R := by
        change riemannianEDistOf g y y ≤ ENNReal.ofReal R
        rw [riemannianEDistOf_self]
        exact bot_le
      have hh := normGradSq_le_chengYau_of_positive_harmonic g hg y hR (q := 0)
        le_rfl hu.contMDiffOn (fun x _ => hpos x) (fun x _ => hharm x)
        (fun x _ v => by simpa using hRic x (mem_univ x) v) hy
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using hh
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb) (normGradSqFun_nonneg g u y)
  exact (isLocallyConstant_of_mfderiv_eq_zero (hu.mdifferentiable (by simp))
    (fun y => normGradSqFun_eq_zero_iff.mp (hzero y))).apply_eq_of_preconnectedSpace

end DifferentialGeometry
