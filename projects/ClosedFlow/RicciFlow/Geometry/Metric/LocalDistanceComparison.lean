/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.LocalBallComparison
import RicciFlow.Geometry.Geodesic.FiniteDistance

/-!
# Local quadratic-form comparison on open and closed intrinsic balls
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- A local upper quadratic-form comparison controls distances to every point
strictly inside the original reference ball, without a minimizing geodesic. -/
theorem riemannianEDistOf_le_of_local_quad
    (g h : SmoothRiemannianMetric I M) (p q : M) {R Q : ℝ}
    (hQ : 0 < Q) (hq : riemannianEDistOf g p q < ENNReal.ofReal R)
    (hlocal : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal R →
      ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v) :
    riemannianEDistOf h p q ≤ ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf g p q := by
  let c := ENNReal.ofReal (Real.sqrt Q)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
  by_contra hn
  have hd : riemannianEDistOf g p q < riemannianEDistOf h p q / c :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa only [mul_comm] using lt_of_not_ge hn)
  obtain ⟨L,hdL,hL⟩ := exists_between (lt_min hd hq)
  obtain ⟨gamma,h0,h1,hgamma,hlen⟩ := exists_riemannianPathELength_lt g p q L hdL
  have hstay (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      riemannianEDistOf g p (gamma s) < ENNReal.ofReal R := by
    have hp := riemannianEDistOf_le_riemannianPathELength g gamma
      (.of_contMDiffOn hgamma.contMDiffOn) hs.1.le
    rw [h0] at hp
    exact hp.trans_lt ((riemannianPathELength_mono g gamma le_rfl hs.2.le).trans_lt
      (hlen.trans (hL.trans_le (min_le_right _ _))))
  have hpath := riemannianPathELength_le_of_quad h g hQ gamma 0 1
    (fun s hs => hlocal (gamma s) (hstay s hs))
  have hdist : riemannianEDistOf h p q ≤ riemannianPathELength h gamma 0 1 := by
    simpa only [h0,h1] using riemannianEDistOf_le_riemannianPathELength h gamma
      (.of_contMDiffOn hgamma.contMDiffOn) (by norm_num : (0:ℝ) ≤ 1)
  have hmul := ENNReal.mul_lt_mul_right hc ENNReal.ofReal_ne_top hlen
  have hfinal := ENNReal.mul_lt_of_lt_div' (hL.trans_le (min_le_left _ _))
  exact (lt_irrefl (riemannianEDistOf h p q)) ((hdist.trans hpath).trans_lt
    (hmul.trans hfinal))
end DifferentialGeometry

namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
/-- Positive-radius closed intrinsic balls are limits of their open balls. -/
theorem riemannian_closedBall_subset_closure_ball
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R) :
    {q | riemannianEDistOf g p q ≤ ENNReal.ofReal R} ⊆
      closure {q | riemannianEDistOf g p q < ENNReal.ofReal R} := by
  intro q hq
  by_cases hi : riemannianEDistOf g p q < ENNReal.ofReal R
  · exact subset_closure hi
  have he : riemannianEDistOf g p q = ENNReal.ofReal R :=
    le_antisymm hq (le_of_not_gt hi)
  have hpq : p ≠ q := by
    rintro rfl
    rw [riemannianEDistOf_self] at he
    exact (ENNReal.ofReal_pos.mpr hR).ne' he.symm
  obtain ⟨γ,hγ,_,hzero,hend,_,hd⟩ := exists_unit_geodesic_of_finite_edist g p q hpq
    (he.trans_ne ENNReal.ofReal_ne_top)
  rw [he,ENNReal.toReal_ofReal hR.le] at hend
  have hc : ContinuousWithinAt γ (Ico 0 R) R := hγ.continuous.continuousWithinAt
  rw [←hend]
  apply hc.mem_closure (by rw [closure_Ico hR.ne]; exact ⟨hR.le,le_rfl⟩)
  intro s hs
  exact (hd s).trans_lt (by
    rw [abs_of_nonneg hs.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hs.2)

/-- Local quadratic comparison extends to the closed reference ball by continuity. -/
theorem riemannianEDistOf_le_of_local_quad_closed
    (g h : SmoothRiemannianMetric I M) (p q : M) {R Q : ℝ}
    (hR : 0 < R) (hQ : 0 < Q) (hq : riemannianEDistOf g p q ≤ ENNReal.ofReal R)
    (hlocal : ∀ x, riemannianEDistOf g p x < ENNReal.ofReal R →
      ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v) :
    riemannianEDistOf h p q ≤ ENNReal.ofReal (Real.sqrt Q) * riemannianEDistOf g p q := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  apply le_on_closure (fun x hx => riemannianEDistOf_le_of_local_quad g h p x hQ hx hlocal)
    (continuous_riemannianEDistOf h p).continuousOn ?_
    (riemannian_closedBall_subset_closure_ball g p hR hq)
  exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    (continuous_riemannianEDistOf g p)).continuousOn
end DifferentialGeometry
