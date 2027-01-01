/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredFlowChart
import RicciFlow.VolumeDichotomy.ParabolicBallTransport
import RicciFlow.VolumeDichotomy.ScalarBlowupFlow

/-! # Two-sided smooth compactness for an escaping sequence at its own scalar scale -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

private theorem small_volume_radius {R K : ℝ} (hR : 0 < R) (hK : 0 < K) :
    ∃ a : ℝ, 0 < a ∧ a + a ≤ R / 4 ∧ a ^ 4 * K ^ 2 ≤ 1 ∧ 16 * K ≤ (a⁻¹)^2 := by
  let a := min (R / 8) ((16 * (K+1))⁻¹)
  have ha : 0 < a := lt_min (by positivity) (inv_pos.mpr (by positivity))
  have h₁ : a ≤ R / 8 := min_le_left _ _
  have h₂ : a ≤ (16 * (K+1))⁻¹ := min_le_right _ _
  have hprod : a * (16 * (K+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 16 * (K+1))).mp (by simpa only [one_div] using h₂)
  have ha1 : a ≤ 1 := by nlinarith [mul_nonneg ha.le hK.le]
  have hsmall : 16 * K * a^2 ≤ 1 := by
    calc
      _ ≤ 16 * K * a := by gcongr; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
      _ ≤ 1 := by nlinarith
  have hsmall' : a^2 * K ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg a) hK.le]
  refine ⟨a, ha, by linarith, ?_, ?_⟩
  · calc
      a^4 * K^2 = (a^2*K)^2 := by ring
      _ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall') (by positivity : 0 ≤ 1 + a^2*K)]
  · rw [inv_pow, ← one_div]
    exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr hsmall

universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by decide)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Extract an actual smoothly convergent spacetime neighborhood centered at the
original points. The future and past widths are both strictly positive. -/
theorem exists_twoSided_scalar_chart_of_cylinders
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : ℕ → M) {m c κ : ℝ} (hm : 0 < m) (hc : 0 < c) (hκ : 0 < κ)
    (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (hvol : ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) κ)
    (hcyl : ∀ᶠ n in atTop, ∀ s ∈ Icc (-c ^ 2) (c ^ 2),
      ∀ y ∈ riemannianBallOf (scalarBlowupMetric hn (hm.trans_le (hfloor n)) 0) (x n) c,
      Real.sqrt (Tensor0SBundle.normSq0S (scalarBlowupMetric hn (hm.trans_le (hfloor n)) s)
        y 4 (metricRm04 (scalarBlowupMetric hn (hm.trans_le (hfloor n)) s) y)) ≤ (c⁻¹) ^ 2) :
    ∃ h r R : ℝ, ∃ hh : 0 < h, h < m / 4 ∧ 0 < r ∧ 0 < R ∧
      Nonempty (CenteredSmoothFlowChart
        (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x (-h) h (by linarith) r R) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  let D := RealTimeInterval.infiniteOpen m 0 hm
  let G := fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))
  let S := fun n => ({ base.metric := G n } : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
  have hS (n : ℕ) : IsSolutionOn (S n) :=
    scalarBlowupMetric_isSolutionOn hn _ D fun _ ht => lt_of_lt_of_le ht (hfloor n)
  let h := min m (c^2) / 8
  have hh : 0 < h := div_pos (lt_min hm (sq_pos_of_pos hc)) (by norm_num)
  have hm' : h < m / 4 := by dsimp [h]; linarith [min_le_left m (c^2)]
  have hc' : 3*h ≤ c^2 := by dsimp [h]; linarith [min_le_right m (c^2), sq_nonneg c]
  let K := (c⁻¹)^2
  have hK : 0 < K := sq_pos_of_pos (inv_pos.mpr hc)
  let R := Real.exp (-((Module.finrank ℝ E : ℝ)^2 * K * h)) * (c/4)
  have hR : 0 < R := mul_pos (Real.exp_pos _) (by positivity)
  obtain ⟨a, ha, haR, hac, hKscale⟩ := small_volume_radius hR hK
  have hcar : Icc (-3*h) h ⊆ D.carrier := fun v hv => by
    change v < m
    linarith [hv.2]
  have hreg : Ioo (-3*h) h ⊆ D.regular := fun v hv => by
    change v < m
    linarith [hv.2]
  have hstay : ∀ᶠ n in atTop, riemannianClosedBallOf (G n h) (x n) R ⊆
      riemannianBallOf (G n 0) (x n) c := by
    filter_upwards [hcyl] with n hn'
    apply terminal_closedBall_subset_of_local_curvature_bound (S n) (hS n) (x n) hh.le hc hK.le
    · intro v hv
      exact hcar ⟨by linarith [hv.1], hv.2⟩
    · intro v hv
      exact hreg ⟨by linarith [hv.1], hv.2⟩
    · intro v hv
      exact hn' v ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hRm : ∀ᶠ n in atTop, ∀ s ∈ Icc (-3*h) h,
      ∀ y ∈ riemannianClosedBallOf (G n h) (x n) R,
      Real.sqrt (Tensor0SBundle.normSq0S (G n s) y 4 (metricRm04 (G n s) y)) ≤ K := by
    filter_upwards [hcyl, hstay] with n hcyl' hs
    exact fun s ht y hy => hcyl' s ⟨by linarith [ht.1], by linarith [ht.2]⟩ y (hs hy)
  have hv : ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf (G n h) (x n) a,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤ Integral.Measure.riemannianVolumeMeasure
        𝓘(ℝ, E) M (G n h) (riemannianBallOf (G n h) y a) := by
    filter_upwards [hRm] with n hRm'
    intro y hy
    apply scalarBlowupMetric_noncollapse hn hvol _ (lt_of_lt_of_le (by linarith : h < m) (hfloor n))
      y a ha
    intro z hz
    have hdist : z ∈ riemannianClosedBallOf (G n h) (x n) R := by
      have hd := (riemannianEDistOf_triangle (G n h) (x n) y z).trans (add_le_add hy hz.le)
      rw [← ENNReal.ofReal_add ha.le ha.le] at hd
      exact hd.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hb := hRm' h ⟨by linarith, le_rfl⟩ z hdist
    have htrace := scalar_abs_le_rm (G n h) z
    have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) z) = 4 := hdim
    rw [hd] at htrace
    rw [metricRm04_apply] at hb
    change metricScalarAt (G n h) z ≤ (a⁻¹)^2
    norm_num only [Nat.cast_ofNat, Nat.reducePow] at htrace
    exact ((le_abs_self _).trans (htrace.trans
      (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (16 : ℝ))))).trans hKscale
  have hs := exists_centeredSmoothFlowChart S hS x ha.le ha haR hκ hK hac
    (by linarith : -3*h < h) hcar hreg
    (Eventually.of_forall fun n => RiemannianMetricComplete.closedEBall_isCompact
      (scalarBlowupMetric_complete hn (hm.trans_le (hfloor n))
        (lt_of_lt_of_le (by linarith : h < m) (hfloor n))) (x n) R)
    (by
      filter_upwards [hRm] with n hRm'
      intro s ht y hy
      exact (Real.sqrt_le_iff.mp (hRm' s ht y hy)).2) hv
  refine ⟨h, a, R/4, hh, hm', ha, by positivity, ?_⟩
  simpa only [show (-3*h+h)/2 = -h by ring, S, G] using hs

/-- The centered compactness conclusion of Appendix B under the Appendix A
inputs and the Li–Wang spatial volume inequality. No local convergent chart
or injectivity radius is supplied by the caller. -/
theorem exists_twoSided_scalar_chart_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (ν : M → Kernel ℝ M) [∀ y, IsMarkovKernel (ν y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => ν y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => ν y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ κ : ℝ, 0 < κ ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) κ)
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ h r R : ℝ, ∃ hh : 0 < h, h < m / 4 ∧ 0 < r ∧ 0 < R ∧
      Nonempty (CenteredSmoothFlowChart
        (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n)))) x (-h) h
        (by linarith) r R) := by
  obtain ⟨m, hm, hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center
    hn hdim hzero ν hcompare hreg hexclude
  obtain ⟨c, hc, h⟩ := fixed_rescaled_neighborhood_of_zero_avr
    hn hdim hzero ν hcompare hreg hexclude
  obtain ⟨κ, hκ, hv⟩ := hvol
  refine ⟨m, hm, hfloor, ?_⟩
  apply exists_twoSided_scalar_chart_of_cylinders hn hdim x hm hc hκ
    (fun n => hfloor (x n)) hv
  filter_upwards [h x hf hq] with n hn'
  obtain ⟨_, _, hh⟩ := hn'
  exact hh

end RicciFlow.VolumeDichotomy
