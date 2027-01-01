import RicciFlow.CheegerNaber2015.EffectiveRegularity.Minkowski.LimitScales
import RicciFlow.CheegerNaber2015.EffectiveRegularity.Minkowski.Dimension

/-! Metric covering estimates for the original singular set in pointed limits. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Every observed half-ball in a noncollapsed limit admits one covering estimate,
uniform both in the sequence and in the radius of the covering balls. -/
theorem exists_singularLocus_halfBall_cover_bound {n : ℕ} (hn : 4 ≤ n)
    {v η : ℝ} (hv : 0 < v) (hη : 0 < η) : ∃ C > 0, ∀ (M : ℕ → Type)
      [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
      [∀ i, IsManifold (𝓡 n) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (_hg : ∀ i, RiemannianMetricComplete (g i))
      (p : ∀ i, M i),
      (∀ i y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 n) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, v ≤ (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
        (riemannianBallOf (g i) (p i) 1)) → ∀ {X : Type} [MetricSpace X] [ProperSpace X]
        (o : X), TendstoPointedGromovHausdorff M p o → ∀ r : ℝ≥0, 0 < r → r ≤ 1 →
        ∃ F : Finset X, IsCover r (singularLocus n X ∩ closedBall o (1 / 2 : ℝ)) (F : Set X) ∧
          (F.card : ℝ) * (r : ℝ) ^ ((n - 4 : ℕ) + η) ≤ C := by
  obtain ⟨ε, hε, H⟩ := exists_uniform_singularLocus_subset_quantitativeStratum hn hv
  obtain ⟨D, hD, Hpack⟩ := exists_quantitative_stratum_limit_packing.{0} (by omega : 0 < n) hv hε hη
  let d := ((n - 4 : ℕ) : ℝ) + η
  refine ⟨D * 4 ^ d, mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol X _ _ o hlim r hr hr₁
  let t := r / 4
  have ht : 0 < t := div_pos hr (by norm_num)
  have ht₁ : t ≤ 1 := (div_le_self r.property (by norm_num)).trans hr₁
  have hrt : (r : ℝ) = (t : ℝ) * 4 := by dsimp [t]; ring
  have hV i := (ENNReal.ofReal_le_ofReal (hvol i)).trans ENNReal.ofReal_toReal_le
  have HS := H M g hg p hRic hV o hlim t ht
  have hgeo := exists_geodesic_of_complete_riemannian_pointed_limit M g hg p o hlim
  have hK := (isCompact_closedBall o (1 / 2 : ℝ)).inter_left
    (isClosed_quantitativeStratum hgeo (n - 4) ε t)
  obtain ⟨F, hsub, hsep, hcov⟩ := hK.exists_finset_isSeparated_isCover hr.ne'
  refine ⟨F, fun y hy => hcov ⟨HS hy, hy.2⟩, ?_⟩
  have hP := Hpack (n - 4) M g hg p (fun i => ricciBoundedBelow_of_metricRicci_norm_le _ _
    (hRic i)) hvol o hlim ht ht₁ (fun z : F => (z : X)) (fun z => hsub z.property) (by
      intro i j hij
      have hh := hsep i.property j.property (fun e => hij (Subtype.ext e))
      change (r : ℝ≥0∞) < edist (i : X) (j : X) at hh
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hh
      rw [mul_comm, ← hrt]
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.property).mp hh).le)
  rw [Fintype.card_coe] at hP
  change F.card * (r : ℝ) ^ d ≤ D * 4 ^ d
  rw [hrt, Real.mul_rpow (show 0 ≤ (t : ℝ) from t.property) (by norm_num : (0 : ℝ) ≤ 4),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (by norm_num) _)

end DifferentialGeometry
