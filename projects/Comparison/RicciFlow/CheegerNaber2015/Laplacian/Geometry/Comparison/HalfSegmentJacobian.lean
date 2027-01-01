/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Comparison.Volume.RadialJacobian
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovNonpositiveLocal
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count

/-! Jacobian comparison on the latter half of a minimizing radial segment.
Source: Cheeger--Colding 1996, Theorem 2.11, (2.19), printed p. 199. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff _root_.Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation

private theorem hyperbolicDensity_half_bound (d : ℕ) {q t s R : ℝ}
    (hq : 0 ≤ q) (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ 2 * t) (hsR : s ≤ R) :
    hyperbolicDensity q d s ≤
      (2 : ℝ) ^ d * Real.exp (q * (d : ℝ) * R) * hyperbolicDensity q d t := by
  have htmodel : t ≤ hyperbolicSn q t := hyperbolicSn_ge_self hq ht.le
  have hspow : s ^ d ≤ (2 : ℝ) ^ d * hyperbolicDensity q d t := by
    have hb : s ≤ 2 * hyperbolicSn q t := by linarith
    simpa only [mul_pow, hyperbolicDensity] using pow_le_pow_left₀ hs hb d
  have hexp : Real.exp (q * (d : ℝ) * s) ≤ Real.exp (q * (d : ℝ) * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsR (by positivity))
  calc
    _ ≤ s ^ d * Real.exp (q * (d : ℝ) * s) := hyperbolicDen_le d hq hs
    _ ≤ ((2 : ℝ) ^ d * hyperbolicDensity q d t) * Real.exp (q * (d : ℝ) * R) :=
      mul_le_mul hspow hexp (Real.exp_pos _).le (by
        exact mul_nonneg (by positivity) (hyperbolicDensity_pos hq ht).le)
    _ = _ := by ring

section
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

/-- Under a Ricci lower bound on the actual ball, the polar volume density at
an endpoint is controlled by its density on the latter half of the segment. -/
theorem normalPolarJacobian_le_of_half_segment
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) (u : Metric.sphere (0 : E) 1)
    {q t s R : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (hts : t ≤ s)
    (hst : s ≤ 2 * t) (hsR : s < R)
    (hsdom : s ∈ normalPolarRayDomain g hEnorm p u)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    normalPolarJacobian g hEnorm p s u ≤
      (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) *
          normalPolarJacobian g hEnorm p t u := by
  have hs : 0 < s := ht.trans_le hts
  have hcut : ENNReal.ofReal s < cutTime g hEnorm p (normalUnitTangent g p u) := by
    rw [normalPolarRayDomain_eq_cutTime] at hsdom
    exact hsdom.2
  obtain ⟨b, _, hsb, hbcut⟩ := ENNReal.lt_iff_exists_real_btwn.mp hcut
  have hb : 0 < b := ENNReal.ofReal_pos.mp ((show 0 ≤ ENNReal.ofReal s from bot_le).trans_lt hsb)
  have hsb' : s < b := (ENNReal.ofReal_lt_ofReal_iff hb).mp hsb
  let L := (s + min R b) / 2
  have hsmin : s < min R b := lt_min hsR hsb'
  have hsL : s < L := by dsimp [L]; linarith
  have hLR : L < R := by dsimp [L]; linarith [min_le_left R b]
  have hLb : L < b := by dsimp [L]; linarith [min_le_right R b]
  have hL : 0 < L := hs.trans hsL
  have hLcut : ENNReal.ofReal L < cutTime g hEnorm p (normalUnitTangent g p u) :=
    (ENNReal.ofReal_le_ofReal hLb.le).trans_lt hbcut
  have hunit := (normalUnitTangent g p u).property
  have hric := ricciLowerAlong_intrinsicGeodesic_of_ball g hEnorm p
    (normalUnitTangent g p u) hunit (-(q ^ 2)) L R hLR.le hRic
  have hric' :
      let γ := intrinsicGeodesic g hEnorm p (normalUnitTangent g p u)
      ∀ τ ∈ Ioo (0 : ℝ) L,
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) ≤
          ricciTensor g (γ τ) (curveVelocity (I := I) γ τ) (curveVelocity (I := I) γ τ) := by
    intro γ τ hτ
    have h := hric τ hτ
    have hspeed : g.inner (γ τ) (curveVelocity (I := I) γ τ)
        (curveVelocity (I := I) γ τ) = 1 :=
      (intrinsicGeodesic_speedSq_eq g hEnorm p (normalUnitTangent g p u) τ).trans hunit
    change (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) *
      g.inner (γ τ) (curveVelocity (I := I) γ τ) (curveVelocity (I := I) γ τ) ≤
        ricciTensor g (γ τ) (curveVelocity (I := I) γ τ) (curveVelocity (I := I) γ τ) at h
    simpa only [hspeed, mul_one] using h
  have hratio := (radialJacobianComparison g hEnorm hn p u (-(q ^ 2)) L hL hLcut
    (by intro h; nlinarith [sq_nonneg q]) hric').1
      (show t ∈ Ioo (0 : ℝ) L from ⟨ht, hts.trans_lt hsL⟩) ⟨hs, hsL⟩ hts
  simp only [modelDensity, modelRadius_neg_sq q _ hq] at hratio
  change normalPolarJacobian g hEnorm p s u / hyperbolicDensity q _ s ≤
    normalPolarJacobian g hEnorm p t u / hyperbolicDensity q _ t at hratio
  have hcross := (div_le_div_iff₀ (hyperbolicDensity_pos hq hs)
    (hyperbolicDensity_pos hq ht)).mp hratio
  have htcut : ENNReal.ofReal t < cutTime g hEnorm p (normalUnitTangent g p u) :=
    (ENNReal.ofReal_le_ofReal hts).trans_lt hcut
  have htdom : t ∈ normalPolarRayDomain g hEnorm p u := by
    rw [normalPolarRayDomain_eq_cutTime]
    exact ⟨ht, htcut⟩
  have htJ : 0 ≤ normalPolarJacobian g hEnorm p t u :=
    (normalPolarJacobian_pos g hEnorm p t u ht htdom.2).le
  have hmodel := hyperbolicDensity_half_bound (Module.finrank ℝ E - 1) hq ht hs.le hst hsR.le
  have hscaled := mul_le_mul_of_nonneg_left hmodel htJ
  apply (mul_le_mul_iff_left₀ (hyperbolicDensity_pos hq ht)).mp
  nlinarith [hcross.trans hscaled]
end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
