/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeKernelWeight
import RicciFlow.Bamler.Structure.BadCenterChargeAnnulus
import RicciFlow.Bamler.Structure.OriginalSlicingChargeMeasure
import RicciFlow.Analysis.Heat.Evolving.ParabolicVitali
import RicciFlow.Analysis.Heat.Evolving.ConjugateSpacetimeChargeSet

/-! # Localizing the own-pole charge on dyadic P-star balls

In the bad-center covering step of Bamler III, Proposition 17.3, the
pole-kernel integral of the original charge on one stopping window is
dominated by the masses of the dyadic P-star balls `P_j` of radius
`2^j L₀ ρ` for the original charge measure, plus a Gaussian tail times the
total mass. The constant precedes the row, pole, radius and dyadic depth.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
universe u uE
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- The Gaussian weights of the dyadic annuli: `1` on the innermost ball,
and the tail factor at radius `2^j L₀` on the `(j+1)`-st annulus. -/
def annulusGaussianWeight (α L₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => Real.exp (-α * (2 ^ j * L₀) ^ 2 / (144 * (1 - α / 2)))

theorem annulusGaussianWeight_nonneg (α L₀ : ℝ) (j : ℕ) :
    0 ≤ annulusGaussianWeight α L₀ j := by
  cases j with
  | zero => simp only [annulusGaussianWeight, zero_le_one]
  | succ j => exact (Real.exp_pos _).le

/-- Real integrals are bounded by the lintegral of the positive part,
without any integrability or sign hypothesis. -/
theorem ofReal_integral_le_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    exact ENNReal.ofReal_toReal_le
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact bot_le

/-- Covering a point by the dyadic family: inside `P_0` (or with no balls)
the bound with weight `b 0` applies; outside `P_j` the bound with weight
`b (j+1)` applies. No nesting of the balls is needed. -/
theorem le_mul_weighted_indicator_sum {Ω : Type*} (N : ℕ) (b : ℕ → ℝ)
    (hb : ∀ j, 0 ≤ b j) (P : ℕ → Set Ω) (z : Ω) {V D : ℝ} (hD : 0 ≤ D)
    (h0 : z ∈ P 0 ∨ N = 0 → V ≤ D * b 0)
    (hout : ∀ j < N, z ∉ P j → V ≤ D * b (j + 1)) :
    V ≤ D * (∑ j ∈ Finset.range N, b j * (P j).indicator 1 z + b N) := by
  have hsum (n : ℕ) : 0 ≤ ∑ j ∈ Finset.range n, b j * (P j).indicator 1 z :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hb j)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
  induction N with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, zero_add] using h0 (Or.inr rfl)
  | succ n ih =>
    by_cases hn : z ∈ P n
    · have hle : V ≤ D * (∑ j ∈ Finset.range n, b j * (P j).indicator 1 z + b n) := by
        apply ih
        · rintro (hc | hc)
          · exact h0 (Or.inl hc)
          · subst hc; exact h0 (Or.inl hn)
        · intro j hj hz
          exact hout j (by omega) hz
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ hD)
      rw [Finset.sum_range_succ, Set.indicator_of_mem hn, Pi.one_apply, mul_one]
      linarith only [hb (n + 1)]
    · refine (hout n (by omega) hn).trans (mul_le_mul_of_nonneg_left ?_ hD)
      linarith only [hsum (n + 1)]

/-- The P-star ball written with real squared radii. -/
theorem mem_kernelParabolicBall_of_mem_neighborhood
    {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x z : M × ℝ) (r : ℝ) {hr : 0 ≤ r}
    (h : z ∈ kernelParabolicNeighborhood hK x ⟨r, hr⟩ ⟨r ^ 2, sq_nonneg r⟩
      ⟨r ^ 2, sq_nonneg r⟩) :
    z ∈ kernelParabolicBall hK x ⟨r, hr⟩ := by
  simp only [kernelParabolicBall]
  exact h

/-- Bamler III, Proposition 17.3, localization of the own-pole charge:
the pole-kernel integral of the original charge on the stopping window is
dominated by the original charge masses of the dyadic P-star balls of radius
`2^j L₀ ρ`, plus the outermost Gaussian tail times the total mass. The
constant precedes the row, pole, radius, outer factor and depth. -/
theorem exists_original_row_annulus_charge_domination
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {σ α : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hα : α ∈ Ioc (0 : ℝ) (1 / 30720)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
      ∀ {δ : ℝ}, δ ∈ Ioc (0 : ℝ) (1 / 512) →
      X.kernelStart ≤ splittingStart X.time δ 1 →
      Icc X.kernelStart X.time ⊆ X.domain.regular → -A ≤ X.entropy → X.almostStatic δ →
      ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
      IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
      ∀ {t ρ : ℝ}, t ∈ Icc (-2 : ℝ) (-1) → ∀ (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 10)),
      ∀ q : X.data.M,
      kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q ≤ F →
      ∀ (L₀ : ℝ) (hL₀ : 2 * Real.sqrt (2 * Hn 4) + 2 ≤ L₀) (N : ℕ),
      X.kernelStart ≤ t - (2 ^ N * L₀ * ρ) ^ 2 → ∀ {β : ℝ}, 0 < β →
      ρ ^ 4 * (∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x,
          twoCoordinateSlicingCharge X.data.S.base.metric y β s x
            ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
        C * (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
            (X.slicingChargeMeasure y α β (kernelParabolicBall X.isKernel (q, t)
              ⟨2 ^ j * L₀ * ρ, mul_nonneg (mul_nonneg (pow_nonneg zero_le_two j)
                (by linarith only [hL₀, Real.sqrt_nonneg (2 * Hn 4)])) hρ.1.le⟩)).toReal +
          annulusGaussianWeight α L₀ N * (X.slicingChargeMeasure y α β univ).toReal) := by
  have hα2 : α ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hα.1, by linarith only [hα.2]⟩
  have hc₀ : σ ∈ Ioc (0 : ℝ) 1 := ⟨hσ.1, by linarith only [hσ.2]⟩
  obtain ⟨hrate, C₁, hC₁, hloc⟩ :=
    exists_actual_stopping_window_gaussian_localization hdim A F hc₀ hα2
  obtain ⟨C₂, hC₂, htail⟩ := exists_actual_stopping_window_gaussian_tail hdim A F hc₀ hα2
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (C₁ + C₂) * (16 * Real.pi) ^ (2 * α) := ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    exact mul_pos (by linarith only [hC₁, hC₂])
      (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C, hC, ?_⟩
  intro X htime δ hδ ha hJ hN hstatic y hy t ρ ht hρ q hpot L₀ hL₀ N hstart β hβ
  have hL0 : 0 ≤ L₀ := by linarith only [hL₀, Real.sqrt_nonneg (2 * Hn 4)]
  let P : ℕ → Set (X.data.M × ℝ) := fun j => kernelParabolicBall X.isKernel (q, t)
    ⟨2 ^ j * L₀ * ρ, mul_nonneg (mul_nonneg (pow_nonneg zero_le_two j) hL0) hρ.1.le⟩
  have hP (j : ℕ) : MeasurableSet (P j) := measurableSet_kernelParabolicBall X.isKernel _ _
  have hfin := X.original_slicing_charge_measure_finite_and_le hdim A htime hδ ha hJ hN
    hstatic y hy ⟨hα.1.le, hα.2⟩ hβ
  have := hfin.1
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hb := annulusGaussianWeight_nonneg α L₀
  -- time bookkeeping
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : X.kernelStart ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hρsq : ρ ^ 2 ≤ 1 / 100 := by
    nlinarith only [hρ.1, hρ.2, mul_nonneg hρ.1.le (sub_nonneg.mpr hρ.2)]
  have hρsq0 : 0 < ρ ^ 2 := sq_pos_of_pos hρ.1
  have hσρ : σ * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith only [hρsq0, hσ.2]
  have hσρ0 : 0 < σ * ρ ^ 2 := mul_pos hσ.1 hρsq0
  have hle : t - ρ ^ 2 ≤ t - σ * ρ ^ 2 := by linarith only [hσρ]
  have hWband (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) :
      s ∈ Icc (-3 : ℝ) (-1) :=
    ⟨by linarith only [hs.1, ht.1, hρsq], by linarith only [hs.2, ht.2, hσρ0]⟩
  have hWage (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) :
      t - s ∈ Icc (σ * ρ ^ 2) (2 * ρ ^ 2) :=
    ⟨by linarith only [hs.2], by linarith only [hs.1, hρsq0]⟩
  have htb : t ≤ X.time := by rw [htime]; linarith only [ht.2]
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hSR : ∀ r ∈ Ioo X.kernelStart X.time,
      ∀ (x : X.data.M) (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.data.S.base.metric r) x v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner x v v) r := by
    intro r hr x v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hJ (Ioo_subset_Icc_self hr)⟩ x v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  -- pointwise kernel domination on the window
  have hpt (s : ℝ) (hs : s ∈ Icc (t - ρ ^ 2) (t - σ * ρ ^ 2)) (x : X.data.M) :
      ρ ^ 4 * X.kernel q t x s ≤
        C * (X.kernel X.data.basepoint 0 x s * Real.exp (α * kernelPotential
          X.data.S.base.metric X.kernel s 0 X.data.basepoint x)) *
        (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * (P j).indicator 1 (x, s) +
          annulusGaussianWeight α L₀ N) := by
    have hage := hWage s hs
    have hs3 := hWband s hs
    have has : X.kernelStart ≤ s := by linarith only [ha8, hs3.1]
    have hst : s < t := by linarith only [hage.1, hσρ0]
    obtain ⟨w, hw⟩ := X.isKernel.exists_isHnCenter hg hSR has hst.le htb q
    have hK0 : 0 ≤ X.kernel X.data.basepoint 0 x s := by
      have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl
        X.data.basepoint x).le
      simpa only [htime] using hh
    have hk0 : 0 ≤ X.kernel X.data.basepoint 0 x s ^ (1 - α) := Real.rpow_nonneg hK0 _
    have hweight := X.kernel_rpow_one_sub_le_weighted hdim htime
      ⟨hα.1.le, by linarith only [hα.2]⟩ has
      ⟨by linarith only [hs3.1], by linarith only [hs3.2]⟩ x
    have hS0 : 0 ≤ ∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
        (P j).indicator 1 (x, s) + annulusGaussianWeight α L₀ N :=
      add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hb j)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (hb N)
    have hδ4 : δ ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hδ.1, by linarith only [hδ.2]⟩
    calc ρ ^ 4 * X.kernel q t x s ≤ ((C₁ + C₂) * X.kernel X.data.basepoint 0 x s ^ (1 - α)) *
          (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * (P j).indicator 1 (x, s) +
            annulusGaussianWeight α L₀ N) := by
          apply le_mul_weighted_indicator_sum N _ hb P (x, s)
            (mul_nonneg (by linarith only [hC₁, hC₂]) hk0)
          · intro _
            have h1 := hloc X htime hδ4 ha hJ hN hstatic ht hρ hage q hpot w hw x
            have he : Real.exp (-stoppingWindowGaussianDecayRate α *
                (riemannianEDistOf (X.data.S.base.metric s) w x).toReal ^ 2 / ρ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (sq_nonneg _))
                (sq_nonneg _))
            have hA := mul_le_mul_of_nonneg_left he (mul_nonneg hC₁.le hk0)
            have hB := mul_nonneg hC₂.le hk0
            rw [show annulusGaussianWeight α L₀ 0 = 1 from rfl]
            linarith only [h1, hA, hB]
          · intro j hj hz
            have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
            have hL : 2 * Real.sqrt (2 * Hn 4) + 2 ≤ 2 ^ j * L₀ :=
              hL₀.trans (le_mul_of_one_le_left hL0 hpow)
            have hpowN : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hj.le
            have hrad : (2 ^ j * L₀ * ρ) ^ 2 ≤ (2 ^ N * L₀ * ρ) ^ 2 := by
              have h0 : 0 ≤ 2 ^ j * L₀ * ρ :=
                mul_nonneg (mul_nonneg (by positivity) hL0) hρ.1.le
              have h1 : 2 ^ j * L₀ * ρ ≤ 2 ^ N * L₀ * ρ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpowN hL0) hρ.1.le
              exact pow_le_pow_left₀ h0 h1 2
            have hst2 : X.kernelStart ≤ t - (2 ^ j * L₀ * ρ) ^ 2 := by
              linarith only [hstart, hrad]
            have h2 := htail X htime hδ4 ha hJ hN hstatic ht hρ hage q hpot (2 ^ j * L₀) hL
              hst2 w hw x (by
                intro hmem
                apply hz
                exact mem_kernelParabolicBall_of_mem_neighborhood X.isKernel _ _ _ hmem)
            have hB := mul_nonneg (mul_nonneg hC₁.le hk0) (Real.exp_pos
              (-α * (2 ^ j * L₀) ^ 2 / (144 * (1 - α / 2)))).le
            rw [show annulusGaussianWeight α L₀ (j + 1) =
              Real.exp (-α * (2 ^ j * L₀) ^ 2 / (144 * (1 - α / 2))) from rfl]
            linarith only [h2, hB]
      _ = ((C₁ + C₂) * (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
            (P j).indicator 1 (x, s) + annulusGaussianWeight α L₀ N)) *
            X.kernel X.data.basepoint 0 x s ^ (1 - α) := by ring
      _ ≤ ((C₁ + C₂) * (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j *
            (P j).indicator 1 (x, s) + annulusGaussianWeight α L₀ N)) *
            ((16 * Real.pi) ^ (2 * α) * (X.kernel X.data.basepoint 0 x s *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x))) :=
          mul_le_mul_of_nonneg_left hweight (mul_nonneg (by linarith only [hC₁, hC₂]) hS0)
      _ = _ := by rw [hCdef]; ring
  -- the original charge measure, its density and Tonelli
  have hK0 : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg0 := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hDtime : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc X.kernelStart 0 := fun s hs =>
    ⟨by linarith only [ha8, hs.1], by linarith only [hs.2]⟩
  have hbefore : Icc (-4 : ℝ) (-1 / 2) ⊆ Ico X.kernelStart 0 := fun s hs =>
    ⟨(hDtime hs).1, by linarith only [hs.2]⟩
  have hsub : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro s hs
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hs.1, hs.2, hinv, hδ.2]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hQc := X.data.isSolution.twoCoordinateSlicingCharge_continuousOn y
    (hDtime.trans hJ') hys hβ
  have hfc := (kernelPotential_contMDiffOn_earlier hK0 le_rfl X.data.basepoint).continuousOn.mono
    (prod_mono hbefore Subset.rfl)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1)
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hFc : ContinuousOn (Function.uncurry fun s x => macroJacobianTimeCutoff s *
      twoCoordinateSlicingCharge X.data.S.base.metric y β s x *
      Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0 X.data.basepoint x))
      (Icc (-4 : ℝ) (-1 / 2) ×ˢ univ) :=
    ((hχc.mul hQc).mul (Real.continuous_exp.comp_continuousOn (hfc.const_mul α))).congr
      (fun _ _ => rfl)
  have hQ0 := (X.original_slicing_charge_integrable_and_le hdim A htime hδ ha hJ hN
    hstatic y hy ⟨hα.1.le, hα.2⟩ hβ).1
  let H : X.data.M × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (C *
    (∑ j ∈ Finset.range N, annulusGaussianWeight α L₀ j * (P j).indicator 1 z +
      annulusGaussianWeight α L₀ N))
  have hHm : Measurable H :=
    (measurable_const.mul ((Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_one.indicator (hP j))).add
        measurable_const)).ennreal_ofReal
  have hrep := hK0.lintegral_conjugateSpacetimeChargeMeasure hg0
    (by linarith only [ha8] : X.kernelStart < -4) (by norm_num : (-1 / 2 : ℝ) < 0)
    X.data.basepoint _ hFc H hHm
  -- the weighted ball masses
  have hlin : ∫⁻ z, H z ∂X.slicingChargeMeasure y α β ≤ ENNReal.ofReal C *
      (∑ j ∈ Finset.range N, ENNReal.ofReal (annulusGaussianWeight α L₀ j) *
        X.slicingChargeMeasure y α β (P j) +
        ENNReal.ofReal (annulusGaussianWeight α L₀ N) * X.slicingChargeMeasure y α β univ) := by
    refine le_of_le_of_eq (lintegral_le_weighted_ball_masses (N := N) (X.slicingChargeMeasure y α β)
      H 1 measurable_one P hP (fun j => ENNReal.ofReal (annulusGaussianWeight α L₀ j))
      (ENNReal.ofReal (annulusGaussianWeight α L₀ N)) (ENNReal.ofReal C) fun z => ?hdom) ?heq
    case heq => simp only [withDensity_one]
    case hdom =>
      have hterm (j : ℕ) : ENNReal.ofReal (annulusGaussianWeight α L₀ j * (P j).indicator 1 z) =
          ENNReal.ofReal (annulusGaussianWeight α L₀ j) * (P j).indicator 1 z := by
        by_cases hz : z ∈ P j <;> simp [hz]
      apply le_of_eq
      simp only [H, Pi.one_apply, mul_one]
      have hj0 : ∀ j ∈ Finset.range N,
          0 ≤ annulusGaussianWeight α L₀ j * (P j).indicator 1 z := fun j _ =>
        mul_nonneg (hb j) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (Finset.sum_nonneg hj0) (hb N),
        ENNReal.ofReal_sum_of_nonneg hj0]
      simp only [hterm]
  -- the pole-kernel window integral against the weighted macro charge
  have hmain : ENNReal.ofReal (ρ ^ 4 * ∫ s in (t - ρ ^ 2)..(t - σ * ρ ^ 2), ∫ x,
      twoCoordinateSlicingCharge X.data.S.base.metric y β s x
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
      ∫⁻ z, H z ∂X.slicingChargeMeasure y α β := by
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hle]
    calc _ ≤ ENNReal.ofReal (ρ ^ 4) * ∫⁻ s in Ioc (t - ρ ^ 2) (t - σ * ρ ^ 2),
            ∫⁻ x, ENNReal.ofReal (twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s := by
          gcongr
          exact (ofReal_integral_le_lintegral_ofReal _ _).trans
            (lintegral_mono fun s => ofReal_integral_le_lintegral_ofReal _ _)
      _ = ∫⁻ s in Ioc (t - ρ ^ 2) (t - σ * ρ ^ 2), ENNReal.ofReal (ρ ^ 4) *
            ∫⁻ x, ENNReal.ofReal (twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ s in Icc (t - ρ ^ 2) (t - σ * ρ ^ 2), ENNReal.ofReal (ρ ^ 4) *
            ∫⁻ x, ENNReal.ofReal (twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s :=
          lintegral_mono_set Ioc_subset_Icc_self
      _ ≤ ∫⁻ s in Icc (t - ρ ^ 2) (t - σ * ρ ^ 2), ∫⁻ x, ENNReal.ofReal
            ((macroJacobianTimeCutoff s * twoCoordinateSlicingCharge X.data.S.base.metric y β s x *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x)) * X.kernel X.data.basepoint 0 x s) * H (x, s)
              ∂sliceVolume X.data.S.base.metric s := by
          refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun s hs => ?_)
          have hs3 := hWband s hs
          have has : X.kernelStart ≤ s := by linarith only [ha8, hs3.1]
          have hst : s < t := by linarith only [(hWage s hs).1, hσρ0]
          have hKc : Measurable (fun x => ENNReal.ofReal (X.kernel q t x s)) :=
            ((X.isKernel.smooth.contMDiff_spatial has hst htb).continuous.comp
              (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            conjugateKernelMeasure_of_lt _ _ hst]
          refine (lintegral_withDensity_le_lintegral_mul _ hKc _).trans
            (lintegral_mono fun x => ?_)
          have hQx := hQ0 s ⟨by linarith only [hs3.1], by linarith only [hs3.2]⟩ x
          have hKq : 0 ≤ X.kernel q t x s := (X.isKernel.positive s t has hst htb q x).le
          have hK0x : 0 ≤ X.kernel X.data.basepoint 0 x s := by
            have hh := (X.isKernel.positive s X.time has (hst.trans_le htb) le_rfl
              X.data.basepoint x).le
            simpa only [htime] using hh
          have hχ := macroJacobianTimeCutoff_eq_one hs3
          simp only [Pi.mul_apply, H]
          rw [← ENNReal.ofReal_mul (p := ρ ^ 4) (by positivity), ← ENNReal.ofReal_mul hKq,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg
              (macroJacobianTimeCutoff_mem_Icc s).1 hQx) (Real.exp_pos _).le) hK0x)]
          apply ENNReal.ofReal_le_ofReal
          rw [hχ]
          calc X.kernel q t x s * (ρ ^ 4 * twoCoordinateSlicingCharge X.data.S.base.metric y β s x)
              = (ρ ^ 4 * X.kernel q t x s) *
                  twoCoordinateSlicingCharge X.data.S.base.metric y β s x := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hpt s hs x) hQx
            _ = _ := by ring
      _ ≤ ∫⁻ s in Icc (-4 : ℝ) (-1 / 2), ∫⁻ x, ENNReal.ofReal
            ((macroJacobianTimeCutoff s * twoCoordinateSlicingCharge X.data.S.base.metric y β s x *
              Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
                X.data.basepoint x)) * X.kernel X.data.basepoint 0 x s) * H (x, s)
              ∂sliceVolume X.data.S.base.metric s :=
          lintegral_mono_set fun s hs =>
            ⟨by linarith only [(hWband s hs).1], by linarith only [(hWband s hs).2]⟩
      _ = _ := hrep.symm
  -- back to real numbers
  have hterm_ne (j : ℕ) : ENNReal.ofReal (annulusGaussianWeight α L₀ j) *
      X.slicingChargeMeasure y α β (P j) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hsum_ne := ENNReal.sum_ne_top.mpr fun j (_ : j ∈ Finset.range N) => hterm_ne j
  have htail_ne : ENNReal.ofReal (annulusGaussianWeight α L₀ N) *
      X.slicingChargeMeasure y α β univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hR := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C))
    (ENNReal.add_ne_top.mpr ⟨hsum_ne, htail_ne⟩)
  refine ((ENNReal.ofReal_le_iff_le_toReal hR).mp (hmain.trans hlin)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, ENNReal.toReal_add hsum_ne htail_ne,
    ENNReal.toReal_sum fun j _ => hterm_ne j]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb _)]
  rfl

end RicciFlow.Bamler.Structure
