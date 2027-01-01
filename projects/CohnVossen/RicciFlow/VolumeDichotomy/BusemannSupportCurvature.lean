/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.DistanceIndex
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar

/-! A positive terminal curvature contribution in the genuine minimizing
index-form comparison for a surface distance branch. -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A fixed positive-curvature terminal portion gives a negative correction
independent of the length of the minimizing segment. -/
theorem branchRadius_laplacian_le_of_terminal_ricci_pos
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (hdim : Module.finrank ℝ E = 2) (p : M) (u : TangentSpace I p)
    {L a κ : ℝ} (hL : 0 < L) (ha : 0 < a) (haL : 2 * a ≤ L) (hκ : 0 ≤ κ)
    (hu : g.inner p u u = 1)
    (B : ExponentialInverseBranch g hmetric p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = p → η L = intrinsicGeodesic g hmetric p u L →
      arcLength g (intrinsicGeodesic g hmetric p u) 0 L ≤ arcLength g η 0 L)
    (hnonneg : ∀ t ∈ Icc 0 L,
      0 ≤ ricciTensor g (intrinsicGeodesic g hmetric p u t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t))
    (hterminal : ∀ t ∈ Icc (L - a) L,
      κ ≤ ricciTensor g (intrinsicGeodesic g hmetric p u t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t)) :
    laplacian (LeviCivita g) g (branchRadius g B)
      (intrinsicGeodesic g hmetric p u L) ≤ 1 / L - κ * a / 4 := by
  let γ := intrinsicGeodesic g hmetric p u
  let R : ℝ → ℝ := fun t => ricciTensor g (γ t)
    (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)
  have hR : Continuous R := by
    have heq : R = fun t => metricScalarAt g (γ t) / 2 := by
      funext t
      have hspeed : g.inner (γ t) (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t) = 1 :=
        (intrinsicGeodesic_speedSq_eq g hmetric p u t).trans hu
      dsimp only [R]
      rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hdim,
        hspeed, mul_one]
    rw [heq]
    exact ((metricScalar_smooth g).continuous.comp
      (intrinsicGeodesic_contMDiff g hmetric p u).continuous).div_const 2
  let f : ℝ → ℝ := fun t => (1 / L) ^ 2 - (t / L) ^ 2 * R t
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hder (t : ℝ) : deriv (fun s : ℝ => s/L) t = 1 / L :=
    ((hasDerivAt_id t).div_const L).deriv
  have hbound := branchLap_le_ricci_integral_of_minimizing g hmetric p u L hL hu B hsrc hmin
    (fun t => t / L) (contDiff_id.div_const L) (by simp) (div_self hL.ne')
  dsimp only at hbound
  simp only [hdim, Nat.cast_ofNat, hder] at hbound
  norm_num at hbound
  have hbound' : laplacian (LeviCivita g) g (branchRadius g B) (γ L) ≤ ∫ t in 0..L, f t := by
    simpa [f, R, γ] using hbound
  have hsplit : 0 ≤ L - a := by linarith
  have hsplitL : L - a ≤ L := by linarith
  have hfirst : (∫ t in 0..(L - a), f t) ≤ (L - a) * (1 / L) ^ 2 := by
    calc
      _ ≤ ∫ _t in (0 : ℝ)..(L - a), (1 / L) ^ 2 := by
        apply intervalIntegral.integral_mono_on hsplit
          (hf.intervalIntegrable 0 (L - a)) intervalIntegrable_const
        intro t ht
        dsimp [f]
        exact sub_le_self _ (mul_nonneg (sq_nonneg _) (hnonneg t ⟨ht.1, ht.2.trans hsplitL⟩))
      _ = _ := by simp
  have hlast : (∫ t in (L - a)..L, f t) ≤ a * ((1 / L) ^ 2 - κ / 4) := by
    calc
      _ ≤ ∫ _t in (L - a)..L, (1 / L) ^ 2 - κ / 4 := by
        apply intervalIntegral.integral_mono_on hsplitL
          (hf.intervalIntegrable (L - a) L) intervalIntegrable_const
        intro t ht
        have hhalf : (1 : ℝ) / 2 ≤ t / L := (le_div_iff₀ hL).2 (by linarith [ht.1])
        have hsquare : (1 : ℝ) / 4 ≤ (t / L) ^ 2 := by nlinarith
        have hRt : κ ≤ R t := hterminal t ht
        have hprod : κ / 4 ≤ (t / L) ^ 2 * R t := by
          have := mul_le_mul hsquare hRt hκ (le_trans (by norm_num) hsquare)
          nlinarith
        dsimp [f]
        linarith
      _ = _ := by simp; ring
  have htotal : (∫ t in 0..L, f t) ≤ 1 / L - κ * a / 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (L - a))
      (hf.intervalIntegrable (L - a) L)]
    calc
      _ ≤ (L - a) * (1 / L) ^ 2 + a * ((1 / L) ^ 2 - κ / 4) := add_le_add hfirst hlast
      _ = _ := by field_simp [hL.ne']; ring
  exact hbound'.trans htotal

/-- For sufficiently long minimizing segments, the terminal positive curvature
forces the actual distance branch Laplacian to be strictly negative. -/
theorem branchRadius_laplacian_neg_of_terminal_ricci_pos
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricNorm g)
    (hdim : Module.finrank ℝ E = 2) (p : M) (u : TangentSpace I p)
    {L a κ : ℝ} (hL : 0 < L) (ha : 0 < a) (haL : 2 * a ≤ L) (hκ : 0 ≤ κ)
    (hu : g.inner p u u = 1)
    (B : ExponentialInverseBranch g hmetric p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = p → η L = intrinsicGeodesic g hmetric p u L →
      arcLength g (intrinsicGeodesic g hmetric p u) 0 L ≤ arcLength g η 0 L)
    (hnonneg : ∀ t ∈ Icc 0 L,
      0 ≤ ricciTensor g (intrinsicGeodesic g hmetric p u t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t))
    (hterminal : ∀ t ∈ Icc (L - a) L,
      κ ≤ ricciTensor g (intrinsicGeodesic g hmetric p u t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t)
        (curveVelocity (I := I) (intrinsicGeodesic g hmetric p u) t))
    (hlong : 4 < κ * a * L) :
    laplacian (LeviCivita g) g (branchRadius g B)
      (intrinsicGeodesic g hmetric p u L) < 0 := by
  have h := branchRadius_laplacian_le_of_terminal_ricci_pos
    g hmetric hdim p u hL ha haL hκ hu B hsrc hmin hnonneg hterminal
  have hsmall : 1 / L < κ * a / 4 := (div_lt_iff₀ hL).2 (by nlinarith [hlong])
  exact h.trans_lt (sub_neg.mpr hsmall)

end RicciFlow.VolumeDichotomy
