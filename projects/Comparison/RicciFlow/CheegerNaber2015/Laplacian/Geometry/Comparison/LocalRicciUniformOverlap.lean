/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.BufferedRicciCover
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension

/-! Scale-independent overlap for buffered local Ricci covers. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- A dimension-only local multiplicity bound for net radii at most one sixth. -/
def localRicciUniformOverlap (n : ℕ) : ℝ :=
  (Real.exp (((n - 1 : ℕ) : ℝ) * (1 / 2)) * 9 ^ n) ^ 2

/-- The local overlap bound is strictly positive, including at zero dimension. -/
theorem local_ricci_uniform_overlap_pos (n : ℕ) :
    0 < localRicciUniformOverlap n := by
  unfold localRicciUniformOverlap
  positivity

open Classical in
/-- A bounded buffer and local Ricci control give scale-independent overlap.
No global Ricci condition or absolute volume lower bound is required. -/
theorem exists_buffered_ricci_cover_with_uniform_overlap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1 / 6)
    (hbuffer : R + 6 * r < 2) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o R ∧
      (∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      ∀ p : M,
        ((s.filter (fun x => riemannianEDistOf g p x ≤ ENNReal.ofReal (2 * r))).card : ℝ) ≤
          localRicciUniformOverlap (Module.finrank ℝ E) := by
  let n := Module.finrank ℝ E
  let V := hyperbolicRadialVolume 1 (n - 1) (3 * r) /
    hyperbolicRadialVolume 1 (n - 1) (r / 3)
  have hV : 0 ≤ V := (div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by positivity))
    (hyperbolicRadialVolume_pos (by norm_num) (by positivity))).le
  have hn : n - 1 + 1 = n := by have := NeZero.ne n; omega
  have hratio : (3 * r) / (r / 3) = (9 : ℝ) := by field_simp; ring
  have hbound : V ≤ Real.exp (((n - 1 : ℕ) : ℝ) * (1 / 2)) * 9 ^ n := by
    have hh := hyperbolicRadialVolume_ratio_le_power (n - 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 < r / 3)
      (by linarith : r / 3 ≤ 3 * r)
    rw [hratio, hn, one_mul] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨s, hs, hc, ho⟩ := exists_buffered_ricci_cover_with_overlap
    g hg hR hr hbuffer o hRic
  refine ⟨s, hs, hc, ?_⟩
  intro p
  have hh := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) (ho p)
  rw [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hV] at hh
  exact hh.trans (pow_le_pow_left₀ hV hbound 2)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
