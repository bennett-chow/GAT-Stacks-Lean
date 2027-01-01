/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.RiemannianDistancePoint
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Topology.Order.IntermediateValue

/-! Actual level points for continuous approximations to a distance coordinate. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A continuous approximation to the distance from q attains each lower
nearby level on an actual minimizing segment toward q, with explicit distance
control. No regularity or noncriticality of the level set is required. -/
theorem exists_riemannian_level_point_of_close_distance
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x q : M) {f : M → ℝ} {a c ν : ℝ} (hν : 0 ≤ ν) (hax : a ≤ f x)
    (hroom : f x - a + 2 * ν ≤ (riemannianEDistOf g x q).toReal)
    (hf : ContinuousOn f (riemannianClosedBallOf g x (f x - a + 2 * ν)))
    (hclose : ∀ y ∈ riemannianClosedBallOf g x (f x - a + 2 * ν),
      |f y - ((riemannianEDistOf g q y).toReal - c)| ≤ ν) :
    ∃ y : M, f y = a ∧
      (riemannianEDistOf g x y).toReal ≤ f x - a + 2 * ν ∧
      (riemannianEDistOf g x y).toReal + (riemannianEDistOf g y q).toReal =
        (riemannianEDistOf g x q).toReal := by
  let L := (riemannianEDistOf g x q).toReal
  let T := f x - a + 2 * ν
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hTL : T ≤ L := hroom
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, ENNReal.toReal_nonneg⟩
  have hLL : L ∈ Icc 0 L := ⟨ENNReal.toReal_nonneg, le_rfl⟩
  obtain ⟨γ, hzero, hend, hsmooth, hdist⟩ :=
    exists_distance_parametrized_minimizer_of_complete g hg x q
  have hmemL {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hTL⟩
  have hxγ {t : ℝ} (ht : t ∈ Icc 0 T) :
      riemannianEDistOf g x (γ t) = ENNReal.ofReal t := by
    simpa only [hzero, zero_sub, abs_neg, abs_of_nonneg ht.1] using hdist 0 h0L t (hmemL ht)
  have hγq {t : ℝ} (ht : t ∈ Icc 0 T) :
      (riemannianEDistOf g (γ t) q).toReal = L - t := by
    have hh := congrArg ENNReal.toReal (hdist L hLL t (hmemL ht))
    rw [hend, riemannianEDistOf_comm, abs_of_nonneg (sub_nonneg.mpr (hmemL ht).2),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hmemL ht).2)] at hh
    exact hh
  have hmem {t : ℝ} (ht : t ∈ Icc 0 T) :
      γ t ∈ riemannianClosedBallOf g x T := by
    change riemannianEDistOf g x (γ t) ≤ ENNReal.ofReal T
    rw [hxγ ht]
    exact ENNReal.ofReal_le_ofReal ht.2
  have hc : ContinuousOn (fun t => f (γ t)) (Icc (0 : ℝ) T) :=
    hf.comp hsmooth.continuous.continuousOn (fun _ ht => hmem ht)
  have hxmem : x ∈ riemannianClosedBallOf g x T := by
    simpa only [hzero] using hmem (left_mem_Icc.mpr hT)
  have hxclose := hclose x hxmem
  rw [riemannianEDistOf_comm] at hxclose
  have hlast := hclose (γ T) (hmem (right_mem_Icc.mpr hT))
  rw [riemannianEDistOf_comm, hγq (right_mem_Icc.mpr hT)] at hlast
  have hleft : a ≤ f (γ 0) := by simpa only [hzero] using hax
  have hright : f (γ T) ≤ a := by
    have h₀ := (abs_le.mp hxclose).1
    have h₁ := (abs_le.mp hlast).2
    change -ν ≤ f x - (L - c) at h₀
    dsimp only [T] at h₁
    linarith
  obtain ⟨t, ht, hlevel⟩ := intermediate_value_Icc' hT hc ⟨hright, hleft⟩
  refine ⟨γ t, hlevel, ?_, ?_⟩
  · rw [hxγ ht, ENNReal.toReal_ofReal ht.1]
    exact ht.2
  · rw [hxγ ht, ENNReal.toReal_ofReal ht.1, hγq ht]
    dsimp only [L]
    ring
end DifferentialGeometry
