/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Geometry
import RicciFlow.CheegerJiangNaber.Splitting.FromProduct
import RicciFlow.CheegerJiangNaber.Splitting.NearbyRestriction
import RicciFlow.Geometry.Comparison.RicciScale

/-! Active smooth necks yield harmonic splitting on the required buffered ball. -/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Metric
universe u

/-- An active neck supplies a harmonic splitting on the buffered B_4 of the
original basepoint. The tolerance is chosen before the manifold, rank, neck
and active center. Only actual large-ball symmetry and Ricci curvature are
used; no provisional packing estimate or noncollapse is assumed. -/
theorem exists_harmonicSplitting_on_active_neck
    (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
      [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ (k : ℕ) (η : ℝ) (N : NeckGeometry n k δ η p),
        RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
        (∃ x : N.centers, N.radius x ≤ 1) →
        k ≤ n ∧ ∃ u : Fin k → M → ℝ, IsHarmonicSplittingOnBall g u p 4 ε := by
  let ζ := fixedScaleSplittingTolerance n 4 10 ε
  have hζ : 0 < ζ := fixedScaleSplittingTolerance_pos n (by norm_num) (by norm_num) hε
  obtain ⟨θ, hθ, hθ1, Hθ⟩ :=
    exists_harmonicSplitting_of_ghDistClosedBalls_product.{u} n hn (by norm_num : (0 : ℝ) < 8) hζ
  let δ₀ : ℝ≥0 := ⟨θ / 2, (by positivity)⟩
  refine ⟨δ₀, by change (0 : ℝ) < θ / 2; positivity, ?_, ?_⟩
  · change θ / 2 ≤ (1 : ℝ)
    linarith
  intro δ hδ hδ₀ M _ _ _ _ _ _ _ g hg p
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro k η N hRic ⟨x, hx⟩
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδθ : (δ : ℝ) ≤ θ / 2 := hδ₀
  have hδθ' : (δ : ℝ) ≤ θ := by linarith
  have hδ2 : (δ : ℝ) ^ 2 ≤ θ := by nlinarith
  have hnR : 0 ≤ (n : ℝ) - 1 := by exact_mod_cast (show 0 ≤ (n : ℤ) - 1 by omega)
  have hKθ : -θ ≤ N.comparisonCurvature := by
    have hh := N.comparison_lower
    linarith
  have hRθ : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * θ) := by
    apply hRic.mono
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_left hKθ hnR]
  let R : ℝ≥0 := ⟨θ⁻¹, (inv_pos.mpr hθ).le⟩
  have hR : 0 < R := inv_pos.mpr hθ
  have h1R : (1 : ℝ≥0) ≤ R := by
    change (1 : ℝ) ≤ θ⁻¹
    exact one_le_inv₀ hθ |>.mpr hθ1
  have hRδ : R ≤ δ⁻¹ := by
    change θ⁻¹ ≤ ((δ⁻¹ : ℝ≥0) : ℝ)
    rw [NNReal.coe_inv]
    exact inv_anti₀ hδR hδθ'
  obtain ⟨w, _hw⟩ := N.symmetric x R hR (hx.trans h1R) hRδ
  have hclose : ghDistClosedBalls (x : M)
      (SplitCone.vertex : SplitCone k w.link) (Real.toNNReal θ⁻¹) < θ := by
    have hco : R = Real.toNNReal θ⁻¹ := by
      ext; exact (Real.coe_toNNReal _ (inv_pos.mpr hθ).le).symm
    rw [← hco]
    apply w.close.trans
    change (δ : ℝ) ^ 2 * θ⁻¹ < θ
    have hs : (δ : ℝ) ^ 2 < θ ^ 2 := by nlinarith
    exact (mul_inv_lt_iff₀ hθ).mpr (by nlinarith)
  obtain ⟨hk, u, _hu, hsplit⟩ := Hθ M g hg (x : M) hRθ EuclideanCone.vertex hclose
  refine ⟨hk, u, ?_⟩
  have hR1 : RicciBoundedBelow g (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1)) := by
    apply hRic.mono
    simp only [finrank_euclideanSpace_fin]
    have hK1 : -1 ≤ N.comparisonCurvature := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hK1 hnR]
  have hdist : riemannianEDistOf g p (x : M) ≤ ENNReal.ofReal 2 := by
    change edist p (x : M) ≤ ENNReal.ofReal 2
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have hd : dist (x : M) p < 2 := N.centers_subset x.property
    simpa only [dist_comm] using hd.le
  apply hsplit.on_nearby_ball hg hR1 (d := 2) (by norm_num) (by norm_num)
    (by norm_num) hdist hε
  simpa only [finrank_euclideanSpace_fin, show (2 : ℝ) + 8 = 10 by norm_num]
    using (le_rfl : ζ ≤ ζ)

end CheegerJiangNaber
