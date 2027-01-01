/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ModelPotentialCutoff
import RicciFlow.VolumeDichotomy.BallMoment
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.VolumeDistortion
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Zero AVR excludes an admissible curvature cylinder

On the fixed unit ball inside the cylinder, bounded curvature controls volume all the
way to extinction. At time `1 - 1 / s^2` the canonical diffeomorphism gives the image
at least `s^4` times this lower bound in the original metric. Potential monotonicity
and the quadratic lower bound about a minimum put the image in an open ball of
radius `A * s`.

The potential estimate is GSM 235, Theorem 4.3, `GSM235/tex/GRS-Chap-4.tex`,
label `Thm Potential Lower Bound`.
-/

noncomputable section

open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The fixed unit ball retains at least its initial volume divided by exp 64 on every slab. -/
private theorem cylinder_slab_volume_lower
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {x : M} (hc : AdmissibleCurvatureCylinder hn x (5 / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → t < 1 →
      c ≤ (riemannianVolumeMeasure I M (scalarCanonicalMetric hn t)
        (riemannianBallOf g x 1)).toReal := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let U := riemannianBallOf g x 1
  have hopen : IsOpen U :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g x) continuous_const
  have hnonempty : U.Nonempty := ⟨x, by
    change riemannianEDistOf g x x < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    norm_num⟩
  let := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hpos : 0 < riemannianVolumeMeasure I M g U := hopen.measure_pos _ hnonempty
  have hfinite : riemannianVolumeMeasure I M g U ≠ ⊤ := shrinker_ball_volume_ne_top hn x 1
  obtain ⟨C, _, hC⟩ := ball_subset_potential_sublevel hn x
  have hesc := (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn)
    |>.eventually_gt_atTop (C * (1 : ℝ) ^ 2)
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp hesc
  have hUK : U ⊆ K := by
    intro y hy
    by_contra hnot
    have hyC : f y ≤ C * (1 : ℝ) ^ 2 := hC 1 (by norm_num) hy
    have hyout : C * (1 : ℝ) ^ 2 < f y := hout hnot
    exact (not_lt_of_ge hyC) hyout
  have hcompact : IsCompact (closure U) :=
    hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hUK)
  let V := (riemannianVolumeMeasure I M g U).toReal
  have hV : 0 < V := ENNReal.toReal_pos hpos.ne' hfinite
  refine ⟨V / Real.exp 64, div_pos hV (Real.exp_pos _), ?_⟩
  intro t ht ht1
  let D := RealTimeInterval.ancient 1
  let S := canonicalSolutionOn g f 1 hn.1 hn.2.1 D
  have hD : D.carrier ⊆ canonicalTimeDomain 1 := by
    intro u hu
    have hu1 : u < 1 := by simpa [D, RealTimeInterval.ancient_carrier] using hu
    change 0 < 1 - 1 * u
    linarith
  have hS : IsSolutionOn S := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1 D hD
  have hslab : Icc 0 t ⊆ D.carrier := by
    intro u hu
    simpa [D, RealTimeInterval.ancient_carrier] using hu.2.trans_lt ht1
  have hreg : Ioo 0 t ⊆ D.regular := by
    intro u hu
    simpa [D, RealTimeInterval.ancient_regular] using hu.2.trans ht1
  have hcurv : ∀ u ∈ Icc 0 t, ∀ y ∈ U,
      (1 : ℝ) ^ 4 * FlowMetricBall.rmNormSq S u y ≤ 1 := by
    intro u hu y hy
    have hb := hc.2 u (by nlinarith [hu.1]) (by nlinarith [hu.2])
      (hu.2.trans_lt ht1) y (riemannianBallOf_mono g x (by norm_num : (1 : ℝ) ≤ 5 / 2) hy)
    have hs := (Real.sqrt_le_iff.mp hb).2
    change (1 : ℝ) ^ 4 * Tensor0SBundle.normSq0S (scalarCanonicalMetric hn u) y 4
      (metricRm04 (scalarCanonicalMetric hn u) y) ≤ 1
    norm_num at hs ⊢
    linarith
  have hcmp := riemannianVolumeMeasure_le_exp_mul_of_rmNormSq_le hS
    (by norm_num : (0 : ℝ) < 1) hslab hreg hopen.measurableSet hcurv
    (show U ⊆ U from subset_rfl) (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  have hzero : S.base.metric 0 = g := canonicalSolutionOn_metric_zero g f 1 hn.1 hn.2.1 D
  rw [hzero] at hcmp
  have hcmp' : riemannianVolumeMeasure I M g U ≤ ENNReal.ofReal (Real.exp 64) *
      riemannianVolumeMeasure I M (scalarCanonicalMetric hn t) U := by
    apply hcmp.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hdim]
    norm_num
    rw [abs_of_nonneg ht]
    linarith
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M)
    (scalarCanonicalMetric hn t)
  have htfinite : riemannianVolumeMeasure I M (scalarCanonicalMetric hn t) U ≠ ⊤ :=
    ne_top_of_le_ne_top hcompact.measure_lt_top.ne (measure_mono subset_closure)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htfinite) hcmp'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [V, mul_comm] using hreal)

/-- In four dimensions the canonical image at time `1 - 1 / s^2` gains a volume factor `s^4`. -/
private theorem cylinder_image_volume (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (x : M) {s : ℝ} (hs : 1 ≤ s) :
    (riemannianVolumeMeasure I M g ((canonicalPoleDiffeomorph hn (1 - 1 / s ^ 2)) ''
      riemannianBallOf g x 1)).toReal = s ^ 4 *
    (riemannianVolumeMeasure I M (scalarCanonicalMetric hn (1 - 1 / s ^ 2))
      (riemannianBallOf g x 1)).toReal := by
  have hmeas : MeasurableSet (riemannianBallOf g x 1) :=
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g x)
      continuous_const).measurableSet
  have hspos : 0 < s := by linarith
  have htime : 1 - 1 / s ^ 2 ∈ canonicalTimeDomain (1 : ℝ) := by
    apply mem_canonicalTimeDomain_iff.mpr
    have : 0 < 1 / s ^ 2 := one_div_pos.mpr (sq_pos_of_pos hspos)
    nlinarith
  have hscale : 1 - 1 * (1 - 1 / s ^ 2) = (s⁻¹) ^ 2 := by simp [one_div, inv_pow]
  have hsqrt : Real.sqrt (1 - 1 * (1 - 1 / s ^ 2)) = s⁻¹ := by
    rw [hscale, Real.sqrt_sq (inv_pos.mpr hspos).le]
  let Φ := canonicalPoleDiffeomorph hn (1 - 1 / s ^ 2)
  have hset : (Φ.symm : M → M) ⁻¹' riemannianBallOf g x 1 = Φ '' riemannianBallOf g x 1 := by
    ext y
    simp only [mem_preimage, mem_image]
    constructor
    · intro h; exact ⟨Φ.symm y, h, Φ.apply_symm_apply y⟩
    · rintro ⟨z, hz, rfl⟩; simpa using hz
  have hvol : (riemannianVolumeMeasure I M (scalarCanonicalMetric hn (1 - 1 / s ^ 2))
      (riemannianBallOf g x 1)).toReal = (s⁻¹) ^ 4 *
      (riemannianVolumeMeasure I M g (Φ '' riemannianBallOf g x 1)).toReal := by
    rw [scalarCanonicalMetric, canonicalMetricFamily_eq _ _ _ _ _ htime, canonicalMetric,
      riemannianVolumeMeasure_pullback,
      Measure.map_apply Φ.symm.continuous.measurable hmeas, hset,
      volume_scale_apply, hsqrt, hdim, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hspos.le)]
  change (riemannianVolumeMeasure I M g (Φ '' riemannianBallOf g x 1)).toReal = s ^ 4 * _
  rw [hvol, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hspos.ne', one_pow, one_mul]

/-- One potential minimum and one radius constant work for every scale. -/
private theorem cylinder_image_ball_bound
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4) (x : M) :
    ∃ (p : M) (A : ℝ), 0 < A ∧ ∀ s : ℝ, 1 ≤ s →
      (canonicalPoleDiffeomorph hn (1 - 1 / s ^ 2)) '' (riemannianBallOf g x 1) ⊆
        riemannianBallOf g p (A * s) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨p, hp⟩ := normalizedGradientRicciSoliton_exists_potential_minimizer hn
  obtain ⟨C, hC, hball⟩ := ball_subset_potential_sublevel hn x
  let A := 22 * Real.sqrt (1 + C) + 1
  have hC0 : 0 ≤ C := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨p, A, hA, ?_⟩
  intro s hs z hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs0
  have htime : 1 - 1 / s ^ 2 < 1 := by linarith [one_div_pos.mpr hs2]
  have ht0 : 0 ≤ 1 - 1 / s ^ 2 := by
    have : 1 ≤ s ^ 2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_one hs2).mpr this)
  have hmono := scalarCanonicalPotential_antitone hn y (by norm_num : (0 : ℝ) < 1) htime ht0
  have hyC : f y ≤ C := by simpa using hball 1 le_rfl hy
  have hpot : f (canonicalPoleDiffeomorph hn (1 - 1 / s ^ 2) y) ≤ C * s ^ 2 := by
    have hmono' : (1 / s ^ 2) * f (canonicalPoleDiffeomorph hn (1 - 1 / s ^ 2) y) ≤ f y := by
      have hz : scalarCanonicalPotential hn 0 y = f y := by
        simp [scalarCanonicalPotential, canonicalPotential_zero]
      change scalarCanonicalPotential hn (1 - 1 / s ^ 2) y ≤
        scalarCanonicalPotential hn 0 y at hmono
      rw [hz] at hmono
      change (1 - (1 - 1 / s ^ 2)) *
        f (canonicalPoleDiffeomorph hn (1 - 1 / s ^ 2) y) ≤ f y at hmono
      convert hmono using 1
      ring
    apply (mul_le_mul_iff_right₀ (one_div_pos.mpr hs2)).mp
    calc
      (1 / s ^ 2) * f (canonicalPoleDiffeomorph hn (1 - 1 / s ^ 2) y) ≤ C := hmono'.trans hyC
      _ = (1 / s ^ 2) * (C * s ^ 2) := by field_simp
  have hclosed := sublevel_subset_closedBall_at_minimum g f hn hdim hp
    (mul_nonneg hC0 (sq_nonneg s)) hpot
  have hrad : 22 * Real.sqrt (1 + C * s ^ 2) < A * s := by
    have hroot : Real.sqrt (1 + C * s ^ 2) ≤ Real.sqrt (1 + C) * s := by
      have hsone : 1 ≤ s ^ 2 := by nlinarith
      calc
        Real.sqrt (1 + C * s ^ 2) ≤ Real.sqrt ((1 + C) * s ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt (1 + C) * s := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs0.le]
    dsimp [A]
    nlinarith
  change riemannianEDistOf g p _ < ENNReal.ofReal (A * s)
  exact lt_of_le_of_lt hclosed ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hA hs0)).mpr hrad)

/-- Direct scaling contradiction between a curvature cylinder and zero AVR. -/
theorem zeroAVRCylinderExclusion_of_shrinker (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) : ZeroAVRCylinderExclusionStatement hn := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  intro hzero x hc
  obtain ⟨c, hcpos, hlower⟩ := cylinder_slab_volume_lower hn hdim hc
  obtain ⟨p, A, hA, hcontain⟩ := cylinder_image_ball_bound hn hdim x
  have hsmall : ∀ᶠ s : ℝ in atTop,
      (riemannianVolumeMeasure I M g (riemannianBallOf g p (A * s))).toReal /
        (A * s) ^ 4 < c / A ^ 4 :=
    ((hzero p).comp (tendsto_id.const_mul_atTop hA)).eventually_lt_const
      (div_pos hcpos (pow_pos hA 4))
  have hsmall_nat : ∀ᶠ j : ℕ in atTop,
      1 ≤ j ∧
      (riemannianVolumeMeasure I M g (riemannianBallOf g p (A * (j : ℝ)))).toReal /
        (A * (j : ℝ)) ^ 4 < c / A ^ 4 :=
    (eventually_ge_atTop (1 : ℕ)).and
      (tendsto_natCast_atTop_atTop.eventually hsmall)
  obtain ⟨j, hj, hratio⟩ := hsmall_nat.exists
  let s : ℝ := j
  have hs : 1 ≤ s := by
    dsimp [s]
    exact_mod_cast hj
  change (riemannianVolumeMeasure I M g (riemannianBallOf g p (A * s))).toReal /
    (A * s) ^ 4 < c / A ^ 4 at hratio
  have hspos : 0 < s := by linarith
  have htime_nonneg : 0 ≤ 1 - 1 / s ^ 2 := by
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hspos)).mpr hs2)
  have htime_lt : 1 - 1 / s ^ 2 < 1 := by
    have := one_div_pos.mpr (sq_pos_of_pos hspos)
    linarith
  have hl := hlower (1 - 1 / s ^ 2) htime_nonneg htime_lt
  have hm := ENNReal.toReal_mono (shrinker_ball_volume_ne_top hn p (A * s))
    (measure_mono (hcontain s hs))
  rw [cylinder_image_volume hn hdim x hs] at hm
  have hbound : s ^ 4 * c ≤
      (riemannianVolumeMeasure I M g (riemannianBallOf g p (A * s))).toReal :=
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans hm
  have hupper := (div_lt_iff₀ (pow_pos (mul_pos hA hspos) 4)).mp hratio
  have heq : c / A ^ 4 * (A * s) ^ 4 = s ^ 4 * c := by
    rw [mul_pow]
    field_simp [hA.ne']
  rw [heq] at hupper
  exact (not_lt_of_ge hbound) hupper

/-- A normalized four-dimensional zero-AVR shrinker has positive scalar curvature. -/
theorem scalar_pos_of_zero_avr (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (hzero : ∀ o, BallVolumeRatioLimit g o 0) (x : M) :
    0 < metricScalarAt g x := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  exact scalar_pos_of_zero_avr_cylinder_exclusion hn
    (zeroAVRCylinderExclusion_of_shrinker hn hdim) hzero x

end RicciFlow.VolumeDichotomy
