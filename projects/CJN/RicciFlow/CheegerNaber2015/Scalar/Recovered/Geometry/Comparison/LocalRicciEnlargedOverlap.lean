/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.BufferedEnlargedRicciCover
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension

/-! Scale-independent overlap for buffered local Ricci covers. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-- A dimension and enlargement factor bound independent of net scale. -/
def localRicciEnlargedOverlap (n : ℕ) (A : ℝ) : ℝ :=
  (Real.exp ((n - 1 : ℕ) : ℝ) * (3 * (A + 1)) ^ n) ^ 2

/-- The enlarged local overlap bound is positive for every nonnegative enlargement. -/
theorem local_ricci_enlarged_overlap_pos (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 < localRicciEnlargedOverlap n A := by
  unfold localRicciEnlargedOverlap
  positivity

open Classical in
/-- A bounded buffer and local Ricci control give scale-independent overlap.
No global Ricci condition or absolute volume lower bound is required. -/
theorem exists_buffered_ricci_cover_enlarged_uniform
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {R r A : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hA : 1 ≤ A)
    (hr1 : (A + 1) * r ≤ 1) (hbuffer : R + (2 * A + 2) * r < 2) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ s : Finset M, (s : Set M) ⊆ riemannianClosedBallOf g o R ∧
      (∀ y ∈ riemannianClosedBallOf g o R, ∃ x ∈ s,
        riemannianEDistOf g y x ≤ ENNReal.ofReal r) ∧
      ∀ p : M,
        ((s.filter (fun x => riemannianEDistOf g p x ≤ ENNReal.ofReal (A * r))).card : ℝ) ≤
          localRicciEnlargedOverlap (Module.finrank ℝ E) A := by
  have hA0 : 0 ≤ A := by linarith
  let n := Module.finrank ℝ E
  let V := hyperbolicRadialVolume 1 (n - 1) ((A + 1) * r) /
    hyperbolicRadialVolume 1 (n - 1) (r / 3)
  have hV : 0 ≤ V := (div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by positivity))
    (hyperbolicRadialVolume_pos (by norm_num) (by positivity))).le
  have hn : n - 1 + 1 = n := by have := NeZero.ne n; omega
  have hratio : ((A + 1) * r) / (r / 3) = 3 * (A + 1) := by field_simp
  have hbound : V ≤ Real.exp ((n - 1 : ℕ) : ℝ) * (3 * (A + 1)) ^ n := by
    have hh := hyperbolicRadialVolume_ratio_le_power (n - 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 < r / 3)
      (by nlinarith : r / 3 ≤ (A + 1) * r)
    rw [hratio, hn, one_mul] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hr1
  obtain ⟨s, hs, hc, ho⟩ := exists_buffered_ricci_cover_enlarged_overlap
    g hg hR hr hA hbuffer o hRic
  refine ⟨s, hs, hc, ?_⟩
  intro p
  have hh := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) (ho p)
  rw [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hV] at hh
  exact hh.trans (pow_le_pow_left₀ hV hbound 2)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
