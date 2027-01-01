/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CoarseNormalizedFamily
import RicciFlow.CheegerJiangNaber.Transformation.FamilyGramIdentity
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoids

/-! Coarse identity bounds and actual inverse-ellipsoid entry for the chosen normalized family. -/

noncomputable section
open Set Manifold Matrix WithLp
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers

/-- The explicit normalization tolerance retains the rank-weighted error
budget required by the Euclidean near-identity estimate. -/
theorem gramNormalizationTolerance_budget (k : ℕ) (ε : ℝ) :
    32 * ((k : ℝ) + 1) * (gramNormalizationLoss k * gramNormalizationTolerance k ε) ≤ ε := by
  have hL : 0 < gramNormalizationLoss k := lt_of_lt_of_le zero_lt_one
    (one_le_gramNormalizationLoss k)
  have hh : gramNormalizationTolerance k ε ≤
      ε / (32 * ((k : ℝ) + 1) * gramNormalizationLoss k) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hh' := (le_div_iff₀
    (by positivity : 0 < 32 * ((k : ℝ) + 1) * gramNormalizationLoss k)).mp hh
  nlinarith only [hh']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Any exactly normalized family agrees with the independently constructed
coarse family, so it inherits its identity estimate on the overlap. -/
theorem PositiveNormalizedSplittingFamily.norm_sub_one_le_on_fixed_interval
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1)))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ρ r ε θ s : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hρ : 0 < ρ) (hθ : 0 < θ)
    (hδ : δ ≤ coarseNormalizationTolerance (Module.finrank ℝ E) k ρ θ)
    (hrs : r ≤ s) (hρs : ρ ≤ s) (hs : s ≤ 1) :
    ‖F.matrix s - 1‖ ≤ gramNormalizationLoss k * gramNormalizationTolerance k θ := by
  obtain ⟨G, hG⟩ := h.exists_coarse_normalized_family hg hRic hρ (hρs.trans hs) hθ hδ
  rw [F.matrix_eq_of_common_scale G hrs hρs hs]
  exact hG s hρs hs

/-- At a fixed positive coarse scale, the actual chosen family's inverse
ellipsoid contains the Euclidean half-radius ball about the coordinate center. -/
theorem PositiveNormalizedSplittingFamily.ball_subset_inverseEllipsoid_of_fixed_scale
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1)))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ρ r ε s : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hρ : 0 < ρ)
    (hδ : δ ≤ coarseNormalizationTolerance (Module.finrank ℝ E) k ρ 1)
    (hrs : r ≤ s) (hρs : ρ ≤ s) (hs : s ≤ 1)
    (z : EuclideanSpace ℝ (Fin k)) :
    Metric.ball z (s / 2) ⊆ (F.matrix s).inverseEllipsoid z s := by
  let a := gramNormalizationLoss k * gramNormalizationTolerance k 1
  have ha : 0 ≤ a := mul_nonneg (zero_le_one.trans (one_le_gramNormalizationLoss k))
    (gramNormalizationTolerance_pos k zero_lt_one).le
  have hbudget := gramNormalizationTolerance_budget k 1
  have hfactor : 1 + (k : ℝ) * a ≤ 2 := by
    change 32 * ((k : ℝ) + 1) * a ≤ 1 at hbudget
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hclose := F.norm_sub_one_le_on_fixed_interval hg hRic h hρ zero_lt_one hδ hrs hρs hs
  intro w hw
  apply (Matrix.mem_inverseEllipsoid_iff _ (F.det_pos hrs hs).ne' z w s).mpr
  have hn : ‖(F.matrix s).toEuclideanLin (w - z)‖ ≤
      (1 + (k : ℝ) * a) * ‖w - z‖ := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, toLp_ofLp] using
      Matrix.norm_toLp_mulVec_le_of_sub_one (F.matrix s) (ofLp (w - z)) hclose
  have hw' : ‖w - z‖ < s / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
  exact (hn.trans (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))).trans_lt (by linarith)

/-- Coarse entry at scale one quarter, unless the point is already covered
by the initial ellipsoid. The quarter-scale branch includes its domain proof. -/
theorem PositiveNormalizedSplittingFamily.initial_or_quarter_scale_entry
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1)))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ r ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ)
    (F : PositiveNormalizedSplittingFamily g u p r ε)
    (hδ : δ ≤ coarseNormalizationTolerance (Module.finrank ℝ E) k (1 / 4) 1)
    (z : EuclideanSpace ℝ (Fin k)) {w : EuclideanSpace ℝ (Fin k)}
    (hw : w ∈ Metric.ball z (1 / 8)) :
    w ∈ (F.matrix r).inverseEllipsoid z r ∨
      (r ≤ 1 / 4 ∧ w ∈ (F.matrix (1 / 4)).inverseEllipsoid z (1 / 4)) := by
  rcases le_total r (1 / 4) with hr | hr
  · refine Or.inr ⟨hr, ?_⟩
    exact F.ball_subset_inverseEllipsoid_of_fixed_scale hg hRic h (by norm_num) hδ
      hr le_rfl (by norm_num) z
      (by simpa only [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] using hw)
  · apply Or.inl
    apply F.ball_subset_inverseEllipsoid_of_fixed_scale hg hRic h (by norm_num) hδ
      le_rfl hr F.radius_le_one z
    exact Metric.ball_subset_ball (by linarith : (1 / 8 : ℝ) ≤ r / 2) hw

end CheegerJiangNaber
