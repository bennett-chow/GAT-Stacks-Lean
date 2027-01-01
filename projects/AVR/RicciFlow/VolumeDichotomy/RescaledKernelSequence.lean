/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.RescaledKernelHeatBounds

/-! # Uniform heat estimates on compact time windows at an escaping sequence -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Expected squared-gradient defect with the actual rescaled metric,
coordinate and time-changed conjugate heat measure. -/
def rescaledKernelDefect (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) (x : M) {q : ℝ} (hq : 0 < q) (s : ℝ) : ℝ :=
  ∫ y, |normGradSqFun (localSignScaledMetric hn q hq s)
    (localSignCenteredPotential hn q (f x) s) y - 1| ∂μ x (s / q)

theorem rescaledKernelDefect_eq (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) (x : M) {q s : ℝ} (hq : 0 < q) (hs : s < q) (hf : 0 < f x) :
    rescaledKernelDefect hn μ x hq s =
      ∫ y, |(scalarCanonicalPotential hn (s / q) y - (1 - s / q)^2 *
        scalarCanonicalScalar hn (s / q) y) / f x - 1| ∂μ x (s / q) := by
  simp only [rescaledKernelDefect, rescaled_centered_gradient_eq hn hq hs x _ hf]

variable (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
  (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ)
  (x : ℕ → M) (q : ℕ → ℝ) {m : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ q n)
  (hf : Tendsto (fun n => f (x n)) atTop atTop)

private theorem physical_depth {q s m D : ℝ} (hm : 0 < m) (hq : m ≤ q)
    (hs : s ∈ Ico (-D) 0) : |s / q| ≤ D / m := by
  have hq₀ := hm.trans_le hq
  have hD : 0 ≤ D := by linarith [hs.1, hs.2]
  rw [abs_div, abs_of_neg hs.2, abs_of_pos hq₀]
  exact (div_le_div_of_nonneg_right (by linarith [hs.1] : -s ≤ D) hq₀.le).trans
    (div_le_div_of_nonneg_left hD hm hq)

include hdim hk hf hm hfloor in
/-- One constant bounds every second moment on the fixed time window for
all sufficiently large rows. The scale may vary without an upper bound. -/
theorem eventually_rescaled_second_moment_bound {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ s ∈ Ico (-D) 0,
      Integrable (fun y => (localSignCenteredPotential hn (q n) (f (x n)) s y)^2)
        (μ (x n) (s / q n)) ∧
      (∫ y, (localSignCenteredPotential hn (q n) (f (x n)) s y)^2 ∂μ (x n) (s / q n))
        ≤ 2 * D * (1 + 2 * (D / m)) := by
  filter_upwards [hf.eventually_ge_atTop 1] with n hfn
  intro s hs
  have hq := hm.trans_le (hfloor n)
  have ht := div_neg_of_neg_of_pos hs.2 hq
  have hdep := physical_depth hm (hfloor n) hs
  have hF : 0 < f (x n) := zero_lt_one.trans_le hfn
  have hslice := scalarHeatSlice_of_comparison hn hdim μ hk.probability hk.comparison
    (x n) _ ht
  obtain ⟨hi,hb⟩ := rescaled_centered_second_moment hn hdim hq (x n) hF _ hslice
  refine ⟨hi,hb.trans ?_⟩
  have hterm := div_le_self (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (s / q n))) hfn
  apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
  rw [abs_of_neg hs.2]
  linarith [hs.1]

include hdim hk in
theorem rescaledKernelDefect_bound (x : M) {q s B : ℝ} (hq : 0 < q) (hs : s < 0)
    (hf : 0 < f x) (hB : |s / q| ≤ B) :
    rescaledKernelDefect hn μ x hq s ≤
      (Real.sqrt (2 * B * (f x + 2 * B)) + 2 * B + (1 + B)^2 * metricScalarAt g x) / f x := by
  let : IsProbabilityMeasure (μ x (s / q)) := hk.probability _ _
  have ht := div_neg_of_neg_of_pos hs hq
  have hduh := hk.duhamel x _ ht
  apply rescaled_centered_gradient_defect hn hq hs hB x hf _ (scalarHeatSlice_of_comparison
    hn hdim μ hk.probability hk.comparison x _ ht) hduh.scalar_integrable
  have hpos : 0 ≤ ∫ t in Icc (s / q) 0, ∫ y, scalarCanonicalRicciSq hn t y ∂μ x t :=
    integral_nonneg fun t => integral_nonneg (scalarCanonicalRicciSq_nonneg hn t)
  linarith [hduh.scalar_duhamel]

include hdim hk hf in
/-- On every fixed bounded backward slab the expected gradient error tends
to zero uniformly in time. This does not require small scalar curvature at the pole. -/
theorem eventually_rescaledKernelDefect_uniform {D : ℝ} (hD : 0 ≤ D)
    (hr : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Ico (-D) 0,
      rescaledKernelDefect hn μ (x n) (hm.trans_le (hfloor n)) s ≤ ε := by
  have henv := rescaled_kernel_defect_envelope_zero (div_nonneg hD hm.le) hf hr
  filter_upwards [hf.eventually_gt_atTop 0, henv.eventually_le_const hε] with n hfn hb
  intro s hs
  exact (rescaledKernelDefect_bound hn hdim μ hk (x n) _ hs.2 hfn
    (physical_depth hm (hfloor n) hs)).trans hb

include hdim hk in
/-- The Bochner time integral of the gradient defect is meaningful on every
closed interior band. Measurability is inherited from the time kernel. -/
theorem rescaledKernelDefect_integrableOn (x : M) {q a b : ℝ} (hq : 0 < q)
    (hf : 0 < f x) (hab : a ≤ b) (hb : b < 0) :
    IntegrableOn (rescaledKernelDefect hn μ x hq) (Icc a b) := by
  let D := fun t => ∫ y, |(scalarCanonicalPotential hn t y - (1 - t)^2 *
    scalarCanonicalScalar hn t y) / f x - 1| ∂μ x t
  let B := -(a / q)
  let U := (Real.sqrt (2 * B * (f x + 2 * B)) + 2 * B + (1 + B)^2 * metricScalarAt g x) / f x
  have hab' := div_le_div_of_nonneg_right hab hq.le
  have hmeas := hk.defect_time_measurable x (f x) _ _ hf hab' (div_neg_of_neg_of_pos hb hq)
  have hI : IntegrableOn D (Icc (a / q) (b / q)) := by
    apply (integrableOn_const (μ := volume) (s := Icc (a / q) (b / q)) (C := U)
      (by simp [Real.volume_Icc])).mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have htneg := ht.2.trans_lt (div_neg_of_neg_of_pos hb hq)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D t from integral_nonneg fun _ => abs_nonneg _)]
    have hdep : |t| ≤ B := by rw [abs_of_neg htneg]; exact neg_le_neg ht.1
    have hh := rescaledKernelDefect_bound hn hdim μ hk x (q := 1) zero_lt_one htneg hf
      (B := B) (by simpa only [div_one] using hdep)
    rw [rescaledKernelDefect_eq hn μ x zero_lt_one (htneg.trans zero_lt_one) hf] at hh
    simpa only [D, U, div_one] using hh
  have hcomp := ((intervalIntegrable_iff_integrableOn_Icc_of_le hab').mpr hI).comp_mul_right
    (c := q⁻¹)
  have hI' : IntervalIntegrable (fun t => D (t / q)) volume a b := by
    have ha' : a / q / q⁻¹ = a := by field_simp
    have hb' : b / q / q⁻¹ = b := by field_simp
    rw [ha', hb'] at hcomp
    simpa only [div_eq_mul_inv] using hcomp
  apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hI').congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (rescaledKernelDefect_eq hn μ x hq ((hs.2.trans_lt hb).trans hq) hf).symm

end RicciFlow.VolumeDichotomy
