/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.BufferedChosenModelBudget
import RicciFlow.CheegerJiangNaber.Necks.SmoothVolumePinching
import RicciFlow.Geometry.Comparison.RicciScale

/-! The actual positive-time entropy budget from the buffered comparison.
No small entropy-drop assumption or entropy value at time zero is used. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

/-- Uniform positive chosen-model ratio floor for curvature-scale noncollapse `v`. -/
def neckEntropyRatioFloor (n : ℕ) (v : ℝ) : ℝ :=
  (v / modelVolume (-1) n 2) / Real.exp ((n - 1 : ℕ) : ℝ)

theorem neckEntropyRatioFloor_pos {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    0 < neckEntropyRatioFloor n v :=
  div_pos (div_pos hv (modelVolume_pos hn (by norm_num) ⟨by norm_num, by norm_num⟩))
    (Real.exp_pos _)

/-- Exact comparison budget, with the curvature-scale volume parameter retained. -/
def neckEntropyComparisonError (n : ℕ) (v δ ε : ℝ) : ℝ :=
  2 * ε + 4 * δ * ((n - 1 : ℕ) : ℝ) + δ ^ 2 / neckEntropyRatioFloor n v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The buffered comparison and actual neck geometry give the exact upper
budget used by dyadic telescoping. The radius-zero case uses only positive
times and the explicit upper bound `W(2)+error`. The supplied `v` is the
curvature-scale noncollapse constant, not implicitly the unit-ball constant. -/
theorem smooth_neck_entropy_budget
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} {δ : ℝ≥0} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    {η : ℝ} {p : M} {v Ccut Cerror ε : ℝ} (hv : 0 < v)
    (hvol : v * ((δ : ℝ)⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p (δ : ℝ)⁻¹)) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) →
      ∀ A : LocalEntropySetup g p (δ : ℝ) Ccut,
        A.ComparesVolumeAtTolerance (Module.finrank ℝ E) Cerror ε N.comparisonCurvature
          (4 * (δ : ℝ)) ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) →
        ∀ x : N.centers, (x : M) ∈ ball p (31 / 16) →
          (N.radius x : ℝ) ^ 2 / 4 ≤ 2 → ∃ L : ℝ,
          (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 →
            A.entropy (Module.finrank ℝ E) Cerror t (x : M) ≤ L) ∧
          L - A.entropy (Module.finrank ℝ E) Cerror 2 (x : M) ≤
            neckEntropyComparisonError (Module.finrank ℝ E) v δ ε := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N hRic A hcompare x hx hfloor2
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδsmallR : (δ : ℝ) ≤ 1 / 4 := by exact_mod_cast hδsmall
  have hinv : 4 ≤ (δ : ℝ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hδR).mpr
    linarith
  have hT : (2 : ℝ) ≤ ((δ : ℝ)⁻¹) ^ 2 := by nlinarith
  have hxp : (x : M) ∈ riemannianBallOf g p ((δ : ℝ)⁻¹ / 2) := by
    have he (y z : M) : edist y z = riemannianEDistOf g y z := rfl
    change riemannianEDistOf g p (x : M) < ENNReal.ofReal ((δ : ℝ)⁻¹ / 2)
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact hx.trans_le (by linarith)
  have hdx : riemannianEDistOf g (x : M) p ≤ ENNReal.ofReal (δ : ℝ)⁻¹ := by
    rw [riemannianEDistOf_comm g]
    exact hxp.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hN : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hRicδ : RicciBoundedBelow g (-((n : ℝ) - 1) * (δ : ℝ) ^ 2) := by
    apply hRic.mono
    have hh := mul_le_mul_of_nonneg_left N.comparison_lower hN
    simpa only [mul_neg, neg_mul] using hh
  let c := neckEntropyRatioFloor n v
  have hc : 0 < c := neckEntropyRatioFloor_pos hn hv
  have htime {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
      t ∈ Ioc (0 : ℝ) (((δ : ℝ)⁻¹) ^ 2) := ⟨ht, ht2.trans hT⟩
  have hfloor {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
      c ≤ (smoothVolumeRatio g N.comparisonCurvature (x : M) (Real.sqrt t)).toReal := by
    have hs : Real.sqrt t ≤ (δ : ℝ)⁻¹ := by
      simpa only [Real.sqrt_sq (inv_pos.mpr hδR).le] using Real.sqrt_le_sqrt (ht2.trans hT)
    exact smoothVolumeRatio_chosen_model_uniform_lower g hg hδR hv.le
      N.comparison_lower N.comparison_nonpos hRicδ p (x : M) hdx hvol
      (Real.sqrt_pos.mpr ht) hs
  have hbudget {t : ℝ} (ht : 0 < t) (htfloor : (N.radius x : ℝ) ^ 2 / 4 ≤ t)
      (ht2 : t ≤ 2) :
      |A.entropy n Cerror t (x : M) - A.entropy n Cerror 2 (x : M)| ≤
        neckEntropyComparisonError n v δ ε := by
    have hpinch := smooth_neck_buffered_volume_pinching g hg hδ hδsmall N hRic x
    have he := hcompare.entropy_drop_chosen_model hg hδR.le
      N.comparison_lower N.comparison_nonpos hxp (htime ht ht2)
      (htime (by norm_num : (0 : ℝ) < 2) le_rfl) (by linarith) (by norm_num)
      (hpinch t ht htfloor ht2) (hpinch 2 (by norm_num) hfloor2 le_rfl)
      hc (hfloor ht ht2) (hfloor (by norm_num : (0 : ℝ) < 2) le_rfl)
    have hs₁ := buffered_neck_pinching_scales hδR hδsmallR
      (N.radius x).coe_nonneg ht htfloor ht2
    have hs₂ := buffered_neck_pinching_scales hδR hδsmallR
      (N.radius x).coe_nonneg (by norm_num : (0 : ℝ) < 2) hfloor2 le_rfl
    have hd := smooth_neck_volume_pinching_between g hg N hRic x (Real.sqrt t) (Real.sqrt 2)
      (Real.sqrt_pos.mpr ht) (by positivity) hs₁.2.2.2.1 hs₁.2.2.2.2
      hs₂.2.2.2.1 hs₂.2.2.2.2
    have hdiv := div_le_div_of_nonneg_right hd.le hc.le
    have hsqrt : Real.sqrt t + Real.sqrt 2 ≤ 4 := by
      have hst := Real.sq_sqrt ht.le
      have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hst0 := Real.sqrt_nonneg t
      have hs20 := Real.sqrt_nonneg (2 : ℝ)
      have htroot : Real.sqrt t ≤ 2 := by nlinarith only [hst, hst0, ht2]
      have h2root : Real.sqrt 2 ≤ 2 := by nlinarith only [hs2, hs20]
      linarith only [htroot, h2root]
    have hmul := mul_le_mul_of_nonneg_left hsqrt
      (show 0 ≤ (δ : ℝ) * ((n - 1 : ℕ) : ℝ) by positivity)
    dsimp only [neckEntropyComparisonError]
    change |A.entropy n Cerror t (x : M) - A.entropy n Cerror 2 (x : M)| ≤
      2 * ε + 4 * (δ : ℝ) * ((n - 1 : ℕ) : ℝ) + (δ : ℝ) ^ 2 / c
    nlinarith only [he, hdiv, hmul]
  refine ⟨A.entropy n Cerror 2 (x : M) + neckEntropyComparisonError n v δ ε, ?_, ?_⟩
  · intro t ht htfloor ht2
    have hh := (abs_le.mp (hbudget ht htfloor ht2)).2
    linarith
  · dsimp only [n]
    linarith

end CheegerJiangNaber
