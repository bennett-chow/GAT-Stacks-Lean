/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.EndpointHalf

/-! Sharp angular Jacobian comparison for radial contraction at a fixed fraction. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
  Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
  Geometry.Riemannian.Variation Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

omit [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- Radial contraction at the fraction a preserves the available minimizing domain. -/
theorem normalPolarRayDomain_mul_fraction (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm g) (p : M) (u : Metric.sphere (0 : E) 1) {s a : ℝ}
    (hs : s ∈ normalPolarRayDomain g hg p u) (ha : 0 < a) (ha' : a ≤ 1) :
    a * s ∈ normalPolarRayDomain g hg p u := by
  rw [normalPolarRayDomain_eq_cutTime] at hs ⊢
  exact ⟨mul_pos ha hs.1, (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hs.1.le ha')).trans_lt
    hs.2⟩

/-- The Jacobian loss is a^(1−n) times a curvature factor tending to one at small scale. -/
theorem normalPolarJacobian_le_of_radial_contraction (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm g) (hn : 2 ≤ Module.finrank ℝ E) (p : M) (u : Metric.sphere (0 : E) 1)
    {q s a R : ℝ} (hq : 0 ≤ q) (ha : 0 < a) (ha' : a ≤ 1) (hsR : s ≤ R)
    (hs : s ∈ normalPolarRayDomain g hg p u)
    (hRic : ricciBoundedBelowOn g univ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    normalPolarJacobian g hg p s u ≤ a⁻¹ ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) *
        normalPolarJacobian g hg p (a * s) u := by
  let m := Module.finrank ℝ E - 1
  let t := a * s
  have htD := normalPolarRayDomain_mul_fraction g hg p u hs ha ha'
  have ht : 0 < t := mul_pos ha hs.1
  have hts : t ≤ s := mul_le_of_le_one_left hs.1.le ha'
  have hcut := hs
  rw [normalPolarRayDomain_eq_cutTime] at hcut
  obtain ⟨L, _, hsL, hL⟩ := ENNReal.lt_iff_exists_real_btwn.mp hcut.2
  have hLp : 0 < L := ENNReal.ofReal_pos.mp (bot_le.trans_lt hsL)
  have hsl : s < L := (ENNReal.ofReal_lt_ofReal_iff hLp).mp hsL
  have H := (radialJacobianComparison g hg hn p u (-(q ^ 2)) L hLp hL
    (by intro h; nlinarith [sq_nonneg q]) (by
      intro γ b _
      have hv : g.inner (γ b) (curveVelocity (I := I) γ b) (curveVelocity (I := I) γ b) = 1 :=
        (intrinsicGeodesic_speedSq_eq g hg p (normalUnitTangent g p u) b).trans
          (normalUnitTangent g p u).property
      have hh := hRic (γ b) (mem_univ _) (curveVelocity (I := I) γ b)
      rwa [hv, mul_one] at hh)).1 ⟨ht, hts.trans_lt hsl⟩ ⟨hs.1, hsl⟩ hts
  simp only [modelDensity, modelRadius_neg_sq q _ hq] at H
  change normalPolarJacobian g hg p s u / hyperbolicDensity q m s ≤
    normalPolarJacobian g hg p t u / hyperbolicDensity q m t at H
  have hh := (div_le_div_iff₀ (hyperbolicDensity_pos hq hs.1) (hyperbolicDensity_pos hq ht)).mp H
  have hbase : s ≤ a⁻¹ * hyperbolicSn q t := by
    have hyp := mul_le_mul_of_nonneg_left (hyperbolicSn_ge_self hq ht.le) (inv_nonneg.mpr ha.le)
    simpa only [t, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] using hyp
  have hpow := pow_le_pow_left₀ hs.1.le hbase m
  rw [mul_pow] at hpow
  change s ^ m ≤ a⁻¹ ^ m * hyperbolicDensity q m t at hpow
  have hmodel := (hyperbolicDen_le m hq hs.1.le).trans (mul_le_mul hpow
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsR (by positivity))) (Real.exp_pos _).le
    (mul_nonneg (by positivity) (hyperbolicDensity_pos hq ht).le))
  have hJ : 0 ≤ normalPolarJacobian g hg p t u :=
    (normalPolarJacobian_pos g hg p t u ht htD.2).le
  have hscale := mul_le_mul_of_nonneg_left hmodel hJ
  apply (mul_le_mul_iff_left₀ (hyperbolicDensity_pos hq ht)).mp
  change _ ≤ a⁻¹ ^ m * Real.exp (q * (m : ℝ) * R) * normalPolarJacobian g hg p t u *
    hyperbolicDensity q m t
  exact (hh.trans hscale).trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
