import RicciFlow.CheegerNaber2015.Splitting.Restriction
import RicciFlow.CheegerNaber2015.VolumeScales.Geometry
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio

/-! Uniform restriction of an original splitting map to a smaller concentric ball. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Weaken the curvature tolerance in the convention used by Lemma 1.21. -/
theorem Geometry.Riemannian.BonnetMyers.RicciBoundedBelow.weaken_dimension_tolerance
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (Eucl n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (Eucl n) M}
    {d δ : ℝ} (h : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d)) (hd : d ≤ δ) :
    RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) := by
  intro x v
  have hv : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  have hk := mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr (Nat.cast_nonneg (n - 1) (α := ℝ)))
  exact (mul_le_mul_of_nonneg_right hk hv).trans (h x v)

/-- For every fixed smaller radius and target tolerance, Bishop–Gromov
gives a dimension-only threshold on the original splitting error. -/
theorem exists_concentric_componentSplitting_tolerance (n : ℕ) (hn : 0 < n)
    {τ η : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ η ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g)
      (p : M) {k : ℕ} (u : Fin k → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) → IsComponentSplittingOnBall g u p 2 d →
      d ≤ δ → IsComponentSplittingOnBall g u p (2 * τ) η := by
  let a := Real.exp (-(1 * ((n - 1 : ℕ) : ℝ) * 2)) * ((2 * τ) / (2 * 2)) ^ n
  have ha : 0 < a := by dsimp only [a]; positivity
  let D := a⁻¹
  have hD : 0 < D := inv_pos.mpr ha
  have hden : 1 ≤ D + 1 := by linarith
  have hratio : 0 < η / (D + 1) := div_pos hη (by positivity)
  refine ⟨min 1 (η / (D + 1)), lt_min zero_lt_one hratio, min_le_left ..,
    (min_le_right ..).trans (div_le_self hη.le hden), ?_⟩
  intro M _ _ _ _ _ _ _ g hg p k u d hRic hu hd
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (Eucl n) M g
  have hτ2 : 0 < 2 * τ := by positivity
  have hτ2le : 2 * τ ≤ 2 := by linarith
  have hsub := riemannianBallOf_mono g p hτ2le
  have hRic1 := hRic.weaken_dimension_tolerance (hd.trans (min_le_left ..))
  have hcmp := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hg p (q := 1)
    (by norm_num) hτ2 hτ2le (fun y _ v => by simpa using hRic1 y v)
  have hmass : ENNReal.ofReal a * μ (riemannianBallOf g p 2) ≤
      μ (riemannianBallOf g p (2 * τ)) := by
    simpa only [finrank_euclideanSpace_fin, a, μ] using hcmp
  have hinv : μ (riemannianBallOf g p 2) ≤ ENNReal.ofReal D * μ (riemannianBallOf g p (2 * τ)) := by
    have h := mul_le_mul' (le_refl (ENNReal.ofReal D)) hmass
    calc
      _ = ENNReal.ofReal D * (ENNReal.ofReal a * μ (riemannianBallOf g p 2)) := by
        rw [show ENNReal.ofReal D = (ENNReal.ofReal a)⁻¹ from ENNReal.ofReal_inv_of_pos ha,
          ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
          one_mul]
      _ ≤ _ := h
  have hpos := riemannianBall_volume_real_pos g hg p hτ2
  have hd' : d * (D + 1) ≤ η :=
    (le_div_iff₀ (by positivity : 0 < D + 1)).mp (hd.trans (min_le_right ..))
  have hsmall : D * d ^ 2 < η ^ 2 := calc
    D * d ^ 2 < (d * (D + 1)) ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos hu.tolerance_pos) (by positivity : 0 < D ^ 2 + D + 1)]
    _ ≤ η ^ 2 := pow_le_pow_left₀ (mul_nonneg hu.tolerance_pos.le (by positivity)) hd' _
  exact hu.of_subset_of_mass_le hτ2 hτ2le hη
    ((hd.trans (min_le_right ..)).trans (div_le_self hη.le hden)) hD.le hsmall hsub
    (ENNReal.toReal_pos_iff.mp hpos).1.ne' (measure_ne_top_of_subset hsub hu.mass_ne_top) hinv

end DifferentialGeometry
