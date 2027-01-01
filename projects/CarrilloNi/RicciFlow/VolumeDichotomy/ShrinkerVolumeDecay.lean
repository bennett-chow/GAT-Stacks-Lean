/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import DifferentialGeometry.Analysis.Integration.WeightedLaplacian
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! Compact potential cutoffs and the weighted divergence argument for a vanishing
asymptotic volume ratio. The mathematical volume estimate is GSM235,
`tex/GRS-Chap-4.tex`, Corollary `VolumeGrowthScalarBoundedFromBelow`.
The rational-weight argument below only seeks vanishing AVR in dimension four.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth compact cutoff in the proper shrinker potential. -/
def shrinkerPotentialCutoff (f : C^∞⟮I, M; ℝ⟯) (L : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => Analysis.CutoffProfile.value (f x / L),
    Analysis.CutoffProfile.contDiff.contMDiff.comp (f.contMDiff.div_const L)⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem shrinkerPotentialCutoff_mem_Icc (f : C^∞⟮I, M; ℝ⟯) (L : ℝ) (x : M) :
    shrinkerPotentialCutoff f L x ∈ Icc (0 : ℝ) 1 :=
  Analysis.CutoffProfile.mem_Icc _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem shrinkerPotentialCutoff_one {f : C^∞⟮I, M; ℝ⟯} {L : ℝ}
    (hL : 0 < L) {x : M} (hx : f x ≤ L) : shrinkerPotentialCutoff f L x = 1 :=
  Analysis.CutoffProfile.one_of_le_one ((div_le_one hL).2 hx)

theorem shrinkerPotentialCutoff_hasCompactSupport
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (shrinkerPotentialCutoff f L) := by
  exact Analysis.CutoffProfile.hasCompactSupport_value_comp_div f.contMDiff.continuous hL
    (normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap h
      (normalizedGradientRicciSoliton_potential_isProperMap h) (2 * L))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem shrinkerPotentialCutoff_inner_grad_nonpos
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {L : ℝ} (hL : 0 < L) (x : M) :
    g.inner x (gradFun g (shrinkerPotentialCutoff f L) x) (gradFun g f x) ≤ 0 := by
  let ψ : ℝ → ℝ := fun s => Analysis.CutoffProfile.value (s / L)
  have hd : DifferentiableAt ℝ ψ (f x) :=
    (Analysis.CutoffProfile.contDiff.differentiable (by simp) _).comp _
      (differentiableAt_id.div_const L)
  have hder : deriv ψ (f x) = deriv Analysis.CutoffProfile.value (f x / L) / L := by
    simpa only [ψ, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
      ((Analysis.CutoffProfile.contDiff.differentiable (by simp) _).hasDerivAt.comp
        (f x) ((hasDerivAt_id (f x)).div_const L)).deriv
  change g.inner x (gradFun g (fun y => ψ (f y)) x) (gradFun g f x) ≤ 0
  rw [gradFun_comp g hd (f.contMDiff.mdifferentiableAt (by simp)), hder]
  simp only [map_smul, smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (Analysis.CutoffProfile.deriv_nonpos _) hL.le)
    (by simpa only [normGradSqFun_def] using normGradSqFun_nonneg g (f : M → ℝ) x)

/-- The positive rational weight at the critical four-dimensional exponent. -/
def shrinkerVolumeWeight (f : M → ℝ) (x : M) : ℝ := ((4 + f x) ^ 2)⁻¹

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
private theorem shrinkerVolumeWeight_smooth
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (shrinkerVolumeWeight f) := by
  exact ((contMDiff_const.add f.contMDiff).pow 2).inv₀
    (fun x => pow_ne_zero 2 (by
      change 4 + f x ≠ 0
      linarith [normalizedGradientRicciSoliton_potential_nonneg h x]))

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
private theorem shrinkerVolumeWeight_grad_pairing
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (x : M) :
    g.inner x (gradFun g (shrinkerVolumeWeight f) x) (gradFun g f x) =
      (-2 / (4 + f x)^3) * g.inner x (gradFun g f x) (gradFun g f x) := by
  have hp : 4 + f x ≠ 0 := by
    linarith [normalizedGradientRicciSoliton_potential_nonneg h x]
  let ψ : ℝ → ℝ := fun s => ((4 + s)^2)⁻¹
  have hd : HasDerivAt ψ (-2 / (4 + f x)^3) (f x) := by
    apply ((((hasDerivAt_id (f x)).const_add 4).pow 2).inv (pow_ne_zero 2 hp)).congr_deriv
    simp only [id_eq, Pi.pow_apply]
    field_simp [hp]
    ring
  change g.inner x (gradFun g (fun y => ψ (f y)) x) (gradFun g f x) = _
  rw [gradFun_comp g hd.differentiableAt (f.contMDiff.mdifferentiableAt (by simp)),
    hd.deriv]
  simp only [map_smul, smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
private theorem shrinkerVolumeWeight_flux_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hdim : Module.finrank ℝ E = 4) (h : normalizedGradientRicciSoliton g f)
    {δ : ℝ} (hδ : 0 < δ) (hS : ∀ x, δ ≤ metricScalarAt g x)
    (x : M) :
    shrinkerVolumeWeight f x * ΔG g f x +
      g.inner x (gradFun g (shrinkerVolumeWeight f) x) (gradFun g f x) ≤
        shrinkerVolumeWeight f x * (8 / (4 + f x) - δ / 2) := by
  have hf := normalizedGradientRicciSoliton_potential_nonneg h x
  have hp : 0 < 4 + f x := by linarith
  have htr := gradientRicciSoliton_trace h.2.1 x
  have hham := normalizedGradientRicciSoliton_potential_equation h x
  rw [hdim] at htr
  have ht2 : (4 : ℝ) * 1 / 2 = 2 := by norm_num
  simp only [Nat.cast_ofNat] at htr
  rw [ht2] at htr
  rw [shrinkerVolumeWeight_grad_pairing h x]
  unfold shrinkerVolumeWeight
  have hcoef : 0 ≤ 1 - 2 / (4 + f x) := by
    apply sub_nonneg.mpr
    exact (div_le_one hp).2 (by linarith)
  have hcoeftwo : (1 / 2 : ℝ) ≤ 1 - 2 / (4 + f x) := by
    have haux : 2 / (4 + f x) ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hp).2
      linarith
    linarith
  have hprod := mul_le_mul_of_nonneg_left (hS x) hcoef
  have hprod2 := mul_le_mul_of_nonneg_right hcoeftwo hδ.le
  have hred : 2 - metricScalarAt g x -
      2 * g.inner x (gradFun g f x) (gradFun g f x) / (4 + f x) ≤
      8 / (4 + f x) - δ / 2 := by
    have hcalc : 2 - metricScalarAt g x -
        2 * g.inner x (gradFun g f x) (gradFun g f x) / (4 + f x) =
        8 / (4 + f x) - (1 - 2 / (4 + f x)) * metricScalarAt g x := by
      have hG : g.inner x (gradFun g f x) (gradFun g f x) = f x - metricScalarAt g x := by
        linarith
      rw [hG]
      field_simp [ne_of_gt hp]
      ring
    rw [hcalc]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hred (by positivity : 0 ≤ ((4 + f x)^2)⁻¹)
  have hlap : ΔG g f x = 2 - metricScalarAt g x := by linarith
  rw [hlap]
  convert hmul using 1
  field_simp [ne_of_gt hp]
  ring

private theorem shrinkerVolumeWeight_cutoff_integral_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hdim : Module.finrank ℝ E = 4) (h : normalizedGradientRicciSoliton g f)
    {δ : ℝ} (hδ : 0 < δ) (hS : ∀ x, δ ≤ metricScalarAt g x)
    (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ)
    (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχgrad : ∀ x, g.inner x (gradFun g χ x) (gradFun g f x) ≤ 0) :
    (δ / 4) * (∫ x, χ x * shrinkerVolumeWeight f x
      ∂riemannianVolumeMeasure I M g) ≤
        (2 + δ / 4) * (riemannianVolumeMeasure I M g).real {x | f x ≤ 32 / δ} := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let w := shrinkerVolumeWeight f
  have hw := shrinkerVolumeWeight_smooth h
  let q : M → ℝ := fun x => χ x * w x
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := χ.contMDiff.mul hw
  let V := gradG g f
  let X := smoothSmul q hq V
  have hX : HasCompactSupport X := by
    apply HasCompactSupport.of_support_subset_isCompact hχ
    intro x hx
    apply subset_tsupport χ
    intro hz
    apply hx
    change (χ x * w x) • V x = 0
    simp [hz]
  have hdiv (x : M) : divergenceG g X x =
      χ x * (w x * ΔG g f x +
        g.inner x (gradFun g w x) (gradFun g f x)) +
          w x * g.inner x (gradFun g χ x) (gradFun g f x) := by
    rw [divergence_g_smoothSmul]
    change (χ x * w x) * divergenceG g V x + tangentSectionAction V
      ((χ : M → ℝ) * w) x = _
    rw [tangentSectionAction_mul V χ.contMDiff hw x]
    simp only [tangentSectionAction_def]
    rw [← inner_gradFun_right g χ x (V x), ← inner_gradFun_right g w x (V x)]
    simp only [V, grad_g_apply]
    rw [g.symm x (gradFun g f x) (gradFun g χ x),
      g.symm x (gradFun g f x) (gradFun g w x)]
    change (χ x * w x) * ΔG g f x + _ = _
    ring
  have hpoint (x : M) : (δ / 4) * q x ≤
      -divergenceG g X x + (2 + δ / 4) *
        ({x | f x ≤ 32 / δ} : Set M).indicator (fun _ => (1 : ℝ)) x := by
    have hf := normalizedGradientRicciSoliton_potential_nonneg h x
    have hp : 0 < 4 + f x := by linarith
    have hw0 : 0 ≤ w x := by dsimp [w, shrinkerVolumeWeight]; positivity
    have hw1 : w x ≤ 1 := by
      dsimp [w, shrinkerVolumeWeight]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hq0 : 0 ≤ q x := mul_nonneg (hχrange x).1 hw0
    have hq1 : q x ≤ 1 := by
      calc
        _ ≤ 1 * w x := mul_le_mul_of_nonneg_right (hχrange x).2 hw0
        _ ≤ 1 := by simpa only [one_mul] using hw1
    have hflux := shrinkerVolumeWeight_flux_bound hdim h hδ hS x
    have hχflux := mul_le_mul_of_nonneg_left hflux (hχrange x).1
    have hgrad := mul_nonpos_of_nonneg_of_nonpos hw0 (hχgrad x)
    rw [hdiv]
    by_cases hx : f x ≤ 32 / δ
    · rw [Set.indicator_of_mem (show x ∈ {x : M | f x ≤ 32 / δ} from hx)]
      have hfrac : 8 / (4 + f x) ≤ 2 := (div_le_iff₀ hp).2 (by linarith)
      have hqmul := mul_le_mul_of_nonneg_left hfrac hq0
      have hqmul2 := mul_le_mul_of_nonneg_left hq1 (by linarith : 0 ≤ 2 + δ / 4)
      dsimp only [q] at *
      nlinarith
    · rw [Set.indicator_of_notMem (show x ∉ {x : M | f x ≤ 32 / δ} from hx)]
      have hlarge : 32 < δ * f x := by
        have hh : 32 / δ < f x := lt_of_not_ge hx
        simpa only [mul_comm] using (div_lt_iff₀ hδ).1 hh
      have hfrac : 8 / (4 + f x) ≤ δ / 4 := by
        apply (div_le_iff₀ hp).2
        nlinarith
      have hqmul := mul_le_mul_of_nonneg_left hfrac hq0
      dsimp only [q] at *
      nlinarith
  have hqint : Integrable q μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hq.continuous hχ.mul_right
  have hdivint : Integrable (divergenceG g X) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (divergence_g_contMDiff g X).continuous (hasCompactSupport_divergence_g g hX)
  have hcore : IsCompact {x : M | f x ≤ 32 / δ} :=
    normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap h
      (normalizedGradientRicciSoliton_potential_isProperMap h) _
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcoremeas : MeasurableSet {x : M | f x ≤ 32 / δ} :=
    (isClosed_le f.contMDiff.continuous continuous_const).measurableSet
  have hcoreint : Integrable
      (({x | f x ≤ 32 / δ} : Set M).indicator (fun _ => (1 : ℝ))) μ := by
    exact (integrableOn_const (C := (1 : ℝ))
      ((hcore.measure_lt_top (μ := μ)).ne)).integrable_indicator hcoremeas
  have hi := integral_mono (hqint.const_mul (δ / 4))
    (hdivint.neg.add (hcoreint.const_mul (2 + δ / 4))) hpoint
  simp only [Pi.add_apply, Pi.neg_apply] at hi
  rw [integral_const_mul, integral_add (f := fun x => -divergenceG g X x)
      (g := fun x => (2 + δ / 4) * ({x | f x ≤ 32 / δ} : Set M).indicator (fun _ => (1 : ℝ)) x)
      hdivint.neg (hcoreint.const_mul _),
    integral_neg, integral_divergence_eq_zero_of_hasCompactSupport g X hX,
    integral_const_mul, integral_indicator hcoremeas, setIntegral_const,
    smul_eq_mul, mul_one, neg_zero, zero_add] at hi
  exact hi

/-- Uniform critical rational-weight mass on every potential sublevel. -/
theorem normalizedGradientRicciSoliton_uniform_weight_integral_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hdim : Module.finrank ℝ E = 4) (h : normalizedGradientRicciSoliton g f)
    {δ : ℝ} (hδ : 0 < δ) (hS : ∀ x, δ ≤ metricScalarAt g x) :
    ∃ C : ℝ, ∀ L : ℝ,
      (∫ x in {x | f x ≤ L}, shrinkerVolumeWeight f x
        ∂riemannianVolumeMeasure I M g) ≤ C := by
  let μ := riemannianVolumeMeasure I M g
  let B := (2 + δ / 4) * μ.real {x | f x ≤ 32 / δ}
  refine ⟨B / (δ / 4), fun L => ?_⟩
  let R := max 1 L
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let χ := shrinkerPotentialCutoff f R
  have hχ := shrinkerPotentialCutoff_hasCompactSupport h hR
  have hχrange := shrinkerPotentialCutoff_mem_Icc f R
  have hi := shrinkerVolumeWeight_cutoff_integral_bound hdim h hδ hS χ hχ
    hχrange (shrinkerPotentialCutoff_inner_grad_nonpos g f hR)
  have hmass : (∫ x, χ x * shrinkerVolumeWeight f x ∂μ) ≤ B / (δ / 4) := by
    exact (le_div_iff₀ (by positivity : 0 < δ / 4)).2 (by simpa [mul_comm] using hi)
  have hcont := χ.contMDiff.mul (shrinkerVolumeWeight_smooth h)
  have hint : Integrable (fun x => χ x * shrinkerVolumeWeight f x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      hcont.continuous hχ.mul_right
  calc
    _ = ∫ x in {x | f x ≤ L}, χ x * shrinkerVolumeWeight f x ∂μ := by
      apply setIntegral_congr_fun
        (isClosed_le f.contMDiff.continuous continuous_const).measurableSet
      intro x hx
      change shrinkerVolumeWeight f x = χ x * shrinkerVolumeWeight f x
      rw [show χ x = 1 from shrinkerPotentialCutoff_one hR (hx.trans (le_max_right _ _)),
        one_mul]
    _ ≤ ∫ x, χ x * shrinkerVolumeWeight f x ∂μ :=
      setIntegral_le_integral hint (.of_forall fun x =>
        mul_nonneg (hχrange x).1 (by unfold shrinkerVolumeWeight; positivity))
    _ ≤ _ := hmass

end RicciFlow.VolumeDichotomy
