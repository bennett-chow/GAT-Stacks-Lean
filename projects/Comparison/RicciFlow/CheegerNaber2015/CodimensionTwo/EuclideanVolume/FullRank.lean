import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.Area
import RicciFlow.CheegerNaber2015.Slicing.Theorem

/-! Full-dimensional harmonic splitting forces nearly Euclidean volume. -/

noncomputable section
open Manifold Bundle Set Filter MeasureTheory Metric
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The area inequality and image coverage of (1.34) give an arbitrarily sharp
Euclidean lower volume bound for a full-dimensional centered splitting map. -/
theorem exists_full_rank_splitting_volume_tolerance (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g)
      (p : M) (u : Fin n → M → ℝ),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) → IsComponentSplittingOnBall g u p 2 δ →
      (∀ j, u j p = 0) → ENNReal.ofReal (euclideanUnitBallVolume n - η) ≤
        riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) := by
  obtain ⟨d, hd, hd1, hcov⟩ := exists_componentSplitting_image_coverage.{u} n n hn
    (show 0 < η / 2 by positivity)
  let unitVolume := euclideanUnitBallVolume n
  have hsmall : ∀ᶠ a : ℝ in 𝓝 0, (1 + a) ^ n * (unitVolume - η) < unitVolume - η / 2 :=
    (show Continuous (fun a : ℝ => (1 + a) ^ n * (unitVolume - η)) by fun_prop).continuousAt
      |>.eventually_lt_const (by simp only [add_zero, one_pow, one_mul]; linarith)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδs, hδd⟩ := (hpos.and ((hsmall.and (eventually_lt_nhds hd)).filter_mono
    nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, hδd.le.trans hd1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic hu hu0
  let F := euclideanTuple u
  let U := riemannianBallOf g p 1
  let U' := riemannianBallOf g p 2
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  have hFp : F p = 0 := PiLp.ext hu0
  have hc := hcov M g hg p u hRic hu hδd.le
  change volume (ball (F p) 1 \ F '' U) < ENNReal.ofReal (η / 2) at hc
  rw [hFp] at hc
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hU' : IsOpen U' := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hsub : U ⊆ U' := riemannianBallOf_mono g p (by norm_num)
  have hK : 0 < 1 + δ := by linarith
  have hA := volume_image_le_pow_mul_of_coordinate_gradient_bound g F hU.measurableSet
    (fun z hz => ((HorizontalLift.contMDiffOn_euclideanTuple hu.smooth).contMDiffAt
      (hU'.mem_nhds (hsub hz))).mdifferentiableAt (by simp)) hK.le
    (fun z hz i => hu.gradient i z (hsub hz))
  have hmeasure : volume (ball (0 : Euc n) 1) ≤ ENNReal.ofReal (η / 2) +
      ENNReal.ofReal ((1 + δ) ^ n) * μ U := by
    apply le_trans (measure_mono (t := (ball 0 1 \ F '' U) ∪ (F '' U)) _)
      ((measure_union_le _ _).trans (add_le_add hc.le hA))
    exact fun z hz => by by_cases hf : z ∈ F '' U <;> simp [hz, hf]
  rw [euclidean_volume_unit_ball_eq_ofReal_model n hn] at hmeasure
  have hfin : μ U ≠ ⊤ := ne_top_of_le_ne_top hu.mass_ne_top (measure_mono hsub)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩) hmeasure
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (euclideanUnitBallVolume_pos n).le,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (pow_nonneg hK.le n)] at hreal
  have hlow : unitVolume - η ≤ (μ U).toReal := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h (pow_pos hK n)
    dsimp [unitVolume] at *; linarith only [hm, hδs, hreal]
  exact (ENNReal.ofReal_le_ofReal hlow).trans_eq (ENNReal.ofReal_toReal hfin)

end DifferentialGeometry
