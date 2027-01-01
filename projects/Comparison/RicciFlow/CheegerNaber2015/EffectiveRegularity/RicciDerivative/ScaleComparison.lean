import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.ScaledChart
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.ScaleComparison

/-! # Intrinsic curvature scale from the harmonic radius and first Ricci jet -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.HarmonicRadius

universe u
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
local notation "E" => Coordinates n

/-- On a ball with bounded first Ricci jet the curvature scale dominates the capped
uniformly elliptic harmonic radius. -/
theorem exists_regularityScale_ge_ellipticHarmonicRadius_of_ricciJet
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (N D : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (R : ℝ), 0 < R → R ≤ 1 →
      HasRicciJetBoundOn g (riemannianBallOf g p (L * R)) N D →
      ENNReal.ofReal b * min (ENNReal.ofReal R) (ellipticHarmonicRadius g m L p) ≤
        ENNReal.ofReal (regularityScale g p) := by
  obtain ⟨b, hb, hb1, hbound⟩ :=
    exists_regularityScale_bound_of_ricciJet_chart.{u} (n := n) hm L N D
  refine ⟨b, hb, hb1, ?_⟩
  intro M _ _ _ _ _ g p R hR hR1 hJ
  let σ := min (ENNReal.ofReal R) (ellipticHarmonicRadius g m L p)
  have hfin : σ ≠ ⊤ := ((min_le_left ..).trans_lt ENNReal.ofReal_lt_top).ne
  have hσ : ENNReal.ofReal σ.toReal = σ := ENNReal.ofReal_toReal hfin
  have hRσ : σ.toReal ≤ R := by
    have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr
      (show σ ≤ ENNReal.ofReal R from min_le_left ..)
    simpa only [ENNReal.toReal_ofReal hR.le] using this
  change ENNReal.ofReal b * σ ≤ _
  rw [← hσ, ← ENNReal.ofReal_mul hb.le]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hbad
  have hlt : regularityScale g p / b < σ.toReal :=
    (div_lt_iff₀ hb).mpr (by simpa only [mul_comm] using hbad)
  obtain ⟨r, hrlo, hrσ⟩ := exists_between hlt
  have hr : 0 < r := (div_nonneg (regularityScale_nonneg g p) hb.le).trans_lt hrlo
  have hrR := hrσ.le.trans hRσ
  have hrh : ENNReal.ofReal r < σ := by
    rw [← hσ]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr hrσ
  obtain ⟨φ, H⟩ := hasEllipticChart_of_lt_radius hr (hrh.trans_le (min_le_right ..))
  have him : φ '' ball 0 r ⊆ riemannianBallOf g p (L * R) := by
    intro y hy
    exact (H.image_ball_subset_riemannianBall hL hy).trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrR hL.le))
  have hbr := hbound g p r φ H (hrR.trans hR1) (hJ.mono him)
  exact (not_lt_of_ge hbr) (by simpa only [mul_comm] using (div_lt_iff₀ hb).mp hrlo)

end DifferentialGeometry.HarmonicRadius
