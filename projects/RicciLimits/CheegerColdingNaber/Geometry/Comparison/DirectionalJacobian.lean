/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.HalfSegmentJacobian

/-! Exact model comparison along every minimizing radial segment inside
a Ricci-controlled ball. Source: CC I AppendixA.2, printed pp472–473.
This exposes the exact density factor used by directional annular comparison. -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff _root_.Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation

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

/-- The actual polar Jacobian satisfies exact hyperbolic cross comparison
before the cut time; the Ricci bound is required only on the buffered ball. -/
theorem normalPolarJacobian_model_cross_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) (u : Metric.sphere (0 : E) 1)
    {q t s R : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (hts : t ≤ s)
    (hsR : s < R)
    (hsdom : s ∈ normalPolarRayDomain g hEnorm p u)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    normalPolarJacobian g hEnorm p s u * hyperbolicDensity q (Module.finrank ℝ E - 1) t ≤
      normalPolarJacobian g hEnorm p t u * hyperbolicDensity q (Module.finrank ℝ E - 1) s := by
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
  exact hcross
end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
