/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarPoleSecondMomentProof
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.Operator.Gradient.SmoothPairing

/-! # (Q-E) the far-pole gradient energy at bounded age, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7262–7276, with `Prop_inheriting_bounds` (l.2586), `Prop_int_ealphaf` (l.2192) and
`Prop_properties_splitting_map` (l.3824).

The frozen target is J550's (Q-E) `WeakBckwdsDevFarPoleGradEnergyAgeStatement`
(`WeakBckwdsDevStaticConeFarPoleSecondMomentProof.lean`). Route, for slices `tᵢ` of age
`Tᵢ - tᵢ ∈ [1, τ₀]`:

* `integral_abs_le_pole_l2_age`: the pole transfer `integral_abs_le_pole_l2_gen` with the age
  range `[1, 2]` replaced by `[1, τ₀]` (`R = -τ₀`, exponential moment `e^{(n + τ₀)/2}`);
* `WeakBckwdsRowHyps.eventually_scalar_ge_neg_one_age`: `R(tᵢ) ≥ -1` eventually, from the
  universal barrier `R ≥ -n / (2 (tᵢ - (Tᵢ - Dᵢ)))` (`scalar_lower_bound_from_earlier_slice`);
* `WeakBckwdsRowHyps.eventually_nash_age`: `𝒩_{xᵢ,Tᵢ}(Tᵢ - tᵢ) ≥ -Y - (n/2) log τ₀²`
  (`pointedNashEntropy_two_scale` from scale `1`);
* `WeakBckwdsRowHyps.eventually_gram_l2_age`: the diagonal Gram `L²` error at `(xᵢ, Tᵢ)`
  tends to `0` at the slices `tᵢ` (`IsStrongSplittingMap.mono` to `δᵢ = max εᵢ Dᵢ⁻¹`, then
  `gram_rpow_integral_small` at `p = 2`).

Then `∫ |∇yₐ|² dν' ≤ 1 + ∫ ||∇yₐ|² - 1| dν' ≤ 1 + C √κ = 1 + η`.

Closers: (Q-E), (SM-2), `WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement`, (FC-M-Q)
and FC `WeakBckwdsDevStaticConeFarCoordStatement`.

No proof here uses `LemWeakBckwdsPseudoStatement`, (WC1), (WC2), (PW-*), (K′), (D), (D-K),
(K1)/(K1-a), (SC), (FX), hstar, `hessTensorAt` or any spine box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The pole transfer at ages `[1, τ₀]` -/

section PoleTransferAge

variable {E₁ H M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NeZero (Module.finrank ℝ E₁)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₁ H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance instPoleTransferAgeMeas : MeasurableSpace M := borel M
private local instance instPoleTransferAgeBorel : BorelSpace M := ⟨rfl⟩

/-- The comparison coefficient of `integral_abs_le_pole_l2_age` in dimension `n`. -/
def poleL2TransferConstantAge (n : ℕ) (Y : ℝ) (D : ℝ≥0) (τ₀ : ℝ) : ℝ :=
  weightedKernelComparisonConstant n (1 / 4) 0 (-τ₀) Y D 0 0 *
    Real.sqrt (Real.exp (((n : ℝ) + τ₀) / 2))

theorem poleL2TransferConstantAge_pos (n : ℕ) (Y : ℝ) (D : ℝ≥0) (τ₀ : ℝ) :
    0 < poleL2TransferConstantAge n Y D τ₀ :=
  mul_pos (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _)
    (Real.sqrt_pos.mpr (Real.exp_pos _))

/-- **Pole transfer, ages `[1, τ₀]`.** For poles `p, q` with `d_T(p, q) ≤ D`, a slice `s` of
age `T - s ∈ [1, τ₀]` with `R(s) ≥ -1`, and `𝒩_{p,T}(T - s) ≥ -Y`:
`∫ |ψ| dν_{q,T; s} ≤ C(n, Y, D, τ₀) (∫ ψ² dν_{p,T; s})^{1/2}`. The port of
`integral_abs_le_pole_l2_gen` (ages `[1, 2]`). -/
theorem integral_abs_le_pole_l2_age (Y : ℝ) (D : ℝ≥0) {τ₀ : ℝ}
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s T : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (has : a ≤ s) (hs : T - s ∈ Icc (1 : ℝ) τ₀) (p q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s T p)
    (hD : (riemannianEDistOf (S.base.metric T) p q).toReal ≤ D)
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K T q s) ≤
      poleL2TransferConstantAge (Module.finrank ℝ E₁) Y D τ₀ *
        Real.sqrt (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K T p s) := by
  let g := S.base.metric
  let ν := conjugateKernelMeasure g K T p s
  let μ := conjugateKernelMeasure g K T q s
  let f := kernelPotential g K s T p
  let w := fun x => Real.exp ((1 / 4 : ℝ) * f x)
  let C := weightedKernelComparisonConstant (Module.finrank ℝ E₁) (1 / 4) 0 (-τ₀) Y D 0 0
  have hs0 : s < T := by linarith only [hs.1]
  have ha0 : a ≤ T := has.trans hs0.le
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl p
  have hC : 0 < C := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hf : Continuous f := (kernelPotential_contMDiff hK has hs0 le_rfl p).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : M) : 0 ≤ w x := Real.exp_nonneg _
  have hR' (x : M) : -τ₀ / (T - s) ≤ metricScalarAt (g s) x := by
    have hτ : 0 < T - s := sub_pos.mpr hs0
    exact ((div_le_iff₀ hτ).mpr (by linarith only [hs.2] : -τ₀ ≤ -1 * (T - s))).trans
      (hR x)
  have hW : (riemannianWassersteinOne (g T)
      (conjugateKernelProbability g K hK ha0 le_rfl le_rfl p)
      (conjugateKernelProbability g K hK ha0 le_rfl le_rfl q)).toReal ≤
        D * Real.sqrt (T - s) := by
    simp only [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac]
    have hroot : (1 : ℝ) ≤ Real.sqrt (T - s) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [hs.1]
    exact hD.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hroot D.coe_nonneg)
  have hcomp := weighted_kernel_measure_comparison_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (-τ₀) Y D 0 0 (by simp) S hS hK hg hflow hcarrier has hs0
    le_rfl le_rfl le_rfl le_rfl p q hR' (by simp) (by simp) hW (Or.inl hN)
  have hdom : μ ≤ ENNReal.ofReal C • ν.withDensity (fun x => ENNReal.ofReal (w x)) := by
    have hh := hcomp
    simp only [SolutionOn.family_metric, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      withDensity_const, one_smul] at hh
    convert! (postTransparency := .all) hh using 1
  let _ : IsFiniteMeasureOnCompacts ν := inferInstance
  have hiw : Integrable (fun x => |ψ x|) (ν.withDensity (fun x => ENNReal.ofReal (w x))) := by
    apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal (by simp)).mpr
    have hi : Integrable (fun x => |ψ x| * w x) ν := by
      convert! (postTransparency := .all)
        (hψ.abs.mul hw).integrable_of_hasCompactSupport (μ := ν)
          (HasCompactSupport.of_compactSpace _) using 1
    simpa only [ENNReal.toReal_ofReal (hw0 _)] using hi
  have hmeasure := integral_mono_measure hdom
    (Eventually.of_forall (fun x => abs_nonneg (ψ x)))
    (hiw.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal (by simp)] at hmeasure
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] at hmeasure
  have he : Continuous (fun x => Real.exp ((1 / 2 : ℝ) * f x)) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  have hcs := integral_sqrt_mul_sqrt_le (μ := ν)
    ((hψ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => sq_nonneg (ψ x)) (fun x => Real.exp_nonneg ((1 / 2 : ℝ) * f x))
  have hsqrt (x : M) : Real.sqrt (Real.exp ((1 / 2 : ℝ) * f x)) = w x := by
    apply (Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [Pi.pow_apply, Real.sqrt_sq_eq_abs, hsqrt] at hcs
  have hexp := integral_exp_kernelPotential_le S hS hflow hg hK has hs0 le_rfl p
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR
  have hexp3 : (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) ≤
      Real.exp (((Module.finrank ℝ E₁ : ℝ) + τ₀) / 2) := by
    apply hexp.trans
    apply Real.exp_le_exp.mpr
    linarith only [hs.2]
  have hcs3 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp3)
    (Real.sqrt_nonneg (∫ x, ψ x ^ 2 ∂ν)))
  have hcomm : (∫ x, w x * |ψ x| ∂ν) = ∫ x, |ψ x| * w x ∂ν := by
    congr 1
    funext x
    exact mul_comm _ _
  rw [hcomm] at hmeasure
  change (∫ x, |ψ x| ∂μ) ≤ _
  calc
    _ ≤ C * (∫ x, |ψ x| * w x ∂ν) := hmeasure
    _ ≤ C * (Real.sqrt (∫ x, ψ x ^ 2 ∂ν) *
        Real.sqrt (Real.exp (((Module.finrank ℝ E₁ : ℝ) + τ₀) / 2))) :=
      mul_le_mul_of_nonneg_left hcs3 hC.le
    _ = _ := by dsimp only [poleL2TransferConstantAge, C]; ring

end PoleTransferAge

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Row bookkeeping at ages `[1, τ₀]` -/

section Rows

variable {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
  {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- **Scalar curvature `≥ -1` at the slices.** From the universal barrier
`R(tᵢ) > -n / (2 (tᵢ - (Tᵢ - Dᵢ)))` and `Dᵢ → ∞`. -/
theorem WeakBckwdsRowHyps.eventually_scalar_ge_neg_one_age
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hdim : Module.finrank ℝ E = n) (h2n : 2 ≤ n)
    {τ₀ : ℝ} {t : ℕ → ℝ} (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) τ₀) :
    ∀ᶠ i in atTop, ∀ x, (-1 : ℝ) ≤ metricScalarAt ((X i).data.S.base.metric (t i)) x := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2n
  filter_upwards [h.window_tendsto.eventually_ge_atTop (τ₀ + n)] with i hi x
  have : Nonempty (X i).data.M := ⟨x⟩
  have h1 := (ht i).1
  have h2 := (ht i).2
  have hks := h.kernel_start i
  have hreg := h.regular i
  have hat : (X i).time - D i < t i := by linarith
  have hlow := scalar_lower_bound_from_earlier_slice (X i).data.S (X i).data.isSolution hat
    (fun r hr => (X i).domain.regular_subset (hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    (fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩) x
  rw [hdim] at hlow
  have hc : (n : ℝ) ≤ 2 * (t i - ((X i).time - D i)) := by linarith
  have hpos : 0 < 2 * (t i - ((X i).time - D i)) := by linarith
  have hq : (n : ℝ) / (2 * (t i - ((X i).time - D i))) ≤ 1 :=
    (div_le_one hpos).mpr hc
  have hle : (-1 : ℝ) ≤ -(n : ℝ) / (2 * (t i - ((X i).time - D i))) := by
    rw [neg_div]
    linarith
  exact hle.trans hlow.le

/-- **Nash entropy at the slices.** `𝒩_{xᵢ,Tᵢ}(Tᵢ - tᵢ) ≥ -(Y + (n/2) log τ₀²)` eventually
(`pointedNashEntropy_two_scale` from scale `1`, with `R ≥ -1` at `tᵢ`). -/
theorem WeakBckwdsRowHyps.eventually_nash_age
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hdim : Module.finrank ℝ E = n) (h2n : 2 ≤ n)
    {τ₀ : ℝ} {t : ℕ → ℝ} (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) τ₀) :
    ∀ᶠ i in atTop, -(Y + (n : ℝ) / 2 * Real.log (τ₀ ^ 2)) ≤
      pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i) (X i).time
        (X i).data.basepoint := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2n
  filter_upwards [h.eventually_scalar_ge_neg_one_age hdim h2n ht,
    h.window_tendsto.eventually_ge_atTop τ₀] with i hRi hDi
  have h1 := (ht i).1
  have h2 := (ht i).2
  have hks := h.kernel_start i
  have hreg := h.regular i
  set T := (X i).time
  set τ₂ := T - t i with hτ₂
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart T :=
    (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (X i).kernelStart T ⊆ (X i).domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (X i).kernelStart T ⊆ (X i).domain.carrier :=
    hreg.trans (X i).domain.regular_subset
  have e : T - τ₂ = t i := by rw [hτ₂]; ring
  have hNS := pointedNashEntropy_two_scale (X i).data.S (X i).data.isSolution (X i).isKernel hg
    le_rfl hflow hcar (by omega) one_pos h1 (by linarith) (X i).data.basepoint (R₀ := -1)
    (by rw [e]; exact hRi)
  obtain ⟨hQpos, hN2, -⟩ := hNS
  rw [e, hdim] at hN2
  rw [hdim] at hQpos
  have hN3 : (X i).entropy - (n : ℝ) / 2 *
      Real.log (τ₂ / 1 * (1 - (2 * (-1) / (n : ℝ)) * (τ₂ - 1))) ≤
      pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i) T
        (X i).data.basepoint := hN2
  have hc1 : -1 ≤ 2 * (-1 : ℝ) / n := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hc0 : 2 * (-1 : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have hfac0 : 0 ≤ 1 - (2 * (-1) / (n : ℝ)) * (τ₂ - 1) := by
    nlinarith [mul_nonneg (neg_nonneg.mpr hc0) (sub_nonneg.mpr h1)]
  have hfac : 1 - (2 * (-1) / (n : ℝ)) * (τ₂ - 1) ≤ τ₀ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 1 + 2 * (-1) / n)]
  have hQ : τ₂ / 1 * (1 - (2 * (-1) / (n : ℝ)) * (τ₂ - 1)) ≤ τ₀ ^ 2 := by
    rw [div_one, pow_two]
    exact mul_le_mul h2 hfac hfac0 (by linarith)
  have hlog := Real.log_le_log hQpos hQ
  have hlogm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  have hent := h.entropy i
  linarith

/-- **Gram `L²` error at the basepoint.** For every `κ > 0`, eventually
`∫ (|∇yₐ|²(tᵢ) - 1)² dν_{xᵢ,Tᵢ; tᵢ} ≤ κ` for every `a` (`IsStrongSplittingMap.mono` to
`δᵢ = max εᵢ Dᵢ⁻¹`, then `gram_rpow_integral_small` at `p = 2`, `ε' = min (1/(2τ₀)) κ`). -/
theorem WeakBckwdsRowHyps.eventually_gram_l2_age
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {τ₀ : ℝ} (hτ₀ : 1 ≤ τ₀) {t : ℕ → ℝ} (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) τ₀)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in atTop, ∀ a : Fin (n - 2),
      ∫ z, (((X i).data.S.base.metric (t i)).inner z
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z)
          (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z) - 1) ^ 2
        ∂(conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)) ≤ κ := by
  set e : ℝ := min (1 / (2 * τ₀)) κ
  have he0 : 0 < e := lt_min (by positivity) hκ
  have he2 : e ≤ 1 / (2 * τ₀) := min_le_left _ _
  have heinv : 2 * τ₀ ≤ e⁻¹ := by
    rw [le_inv_comm₀ (by positivity) he0]
    simpa only [one_div] using he2
  have he1 : e < 1 := by
    have : 1 / (2 * τ₀) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  set c₀ : ℝ := min (e ^ 2 / 32) (e ^ 3 / (9 * ((3 : ℝ) ^ e⁻¹) ^ 2))
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀1 : c₀ < 1 := by
    have : e ^ 2 / 32 < 1 := by nlinarith
    exact (min_le_left _ _).trans_lt this
  filter_upwards [h.tolerance_tendsto.eventually (gt_mem_nhds hc₀),
    h.window_tendsto.eventually_ge_atTop (max c₀⁻¹ τ₀)] with i hεi hDi a
  have hεpos := h.tolerance_pos i
  have hD1 : c₀⁻¹ ≤ D i := (le_max_left _ _).trans hDi
  have hDτ : τ₀ ≤ D i := (le_max_right _ _).trans hDi
  have hDpos : 0 < D i := (inv_pos.mpr hc₀).trans_le hD1
  have hks := h.kernel_start i
  have hreg := h.regular i
  set δ : ℝ := max (ε i) (D i)⁻¹
  have hδ : 0 < δ := lt_max_of_lt_left hεpos
  have hDinv : (D i)⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ hDpos hc₀]
    exact hD1
  have hδc : δ ≤ c₀ := max_le hεi.le hDinv
  have hδ1 : δ < 1 := hδc.trans_lt hc₀1
  have hy := (h.split i).mono hεpos (le_max_left (ε i) (D i)⁻¹)
  have hδinv : δ⁻¹ ≤ D i := inv_le_of_inv_le₀ hDpos (le_max_right _ _)
  have ha : (X i).kernelStart ≤ splittingStart (X i).time δ 1 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hord := splitting_time_order (T := (X i).time) hδ hδ1 one_pos
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart
      (X i).time := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (splittingStart (X i).time δ 1) (X i).time ⊆ (X i).domain.regular :=
    fun z hz => hreg ⟨ha.trans hz.1.le, hz.2.le⟩
  have hcar : Icc (splittingStart (X i).time δ 1) (splittingEnd (X i).time δ 1) ⊆
      (X i).domain.carrier :=
    fun z hz => (X i).domain.regular_subset (hreg ⟨ha.trans hz.1, hz.2.trans hord.2.le⟩)
  have h1 := (ht i).1
  have h2 := (ht i).2
  have hband : t i ∈ Icc (splittingStart (X i).time e 1) (splittingEnd (X i).time e 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith
  have hp : (2 : ℝ) ∈ Icc (1 : ℝ) e⁻¹ := ⟨by norm_num, by linarith⟩
  have hG := hy.gram_rpow_integral_small (X i).data.isSolution (X i).isKernel hg ha le_rfl
    hflow hcar hδ ⟨he0, he1⟩ hδc one_pos hband hp a a
  simp only [↓reduceIte, Real.rpow_two, sq_abs] at hG
  exact hG.trans (min_le_right _ _)

end Rows

/-! ## (Q-E) and the closers -/

/-- **(Q-E), proved.** `C = poleL2TransferConstantAge n (Y + (n/2) log τ₀²) R⁺ τ₀`,
`κ = (η / C)²`: `∫ |∇yₐ|² dν' ≤ 1 + ∫ ||∇yₐ|² - 1| dν' ≤ 1 + C √κ = 1 + η`. -/
theorem weakBckwdsDevFarPoleGradEnergyAge :
    WeakBckwdsDevFarPoleGradEnergyAgeStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows τ₀ hτ₀ t ht R x' hx' η hη
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set Y' : ℝ := Y + (n : ℝ) / 2 * Real.log (τ₀ ^ 2)
  set C : ℝ := poleL2TransferConstantAge (Module.finrank ℝ E) Y' R.toNNReal τ₀ with hC_def
  have hC : 0 < C := poleL2TransferConstantAge_pos _ _ _ _
  filter_upwards [hrows.eventually_scalar_ge_neg_one_age hdim h2n ht,
    hrows.eventually_nash_age hdim h2n ht,
    hrows.eventually_gram_l2_age hτ₀ ht (κ := (η / C) ^ 2) (by positivity), hx',
    hrows.window_tendsto.eventually_ge_atTop τ₀] with i hRi hNi hGi hxi hDi a
  have h1 := (ht i).1
  have h2 := (ht i).2
  have hks := hrows.kernel_start i
  have hreg := hrows.regular i
  have has : (X i).kernelStart ≤ t i := by linarith
  have hsT : t i < (X i).time := by linarith
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart
      (X i).time := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.carrier :=
    hreg.trans (X i).domain.regular_subset
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i a (t i)) := contMDiffOn_univ.mp
    ((hrows.smooth i a).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨by linarith, hsT.le⟩, mem_univ x⟩))
  set G : (X i).data.M → ℝ := fun z => ((X i).data.S.base.metric (t i)).inner z
    (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z)
    (gradientFun ((X i).data.S.base.metric (t i)) (y i a (t i)) z)
  have hGc : Continuous G :=
    (RicciFlow.Geometry.Operator.contMDiff_gradient_pairing _ hf hf).continuous
  have hD : (riemannianEDistOf ((X i).data.S.base.metric (X i).time) (X i).data.basepoint
      (x' i)).toReal ≤ (R.toNNReal : ℝ) := hxi.trans (Real.le_coe_toNNReal R)
  have hNi' : -Y' ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i) (X i).time
      (X i).data.basepoint := hNi
  have htr := integral_abs_le_pole_l2_age Y' R.toNNReal (X i).data.S (X i).data.isSolution
    (X i).isKernel hg hflow hcar has (ht i) (X i).data.basepoint (x' i) hRi hNi' hD
    (fun z => G z - 1) (hGc.sub continuous_const)
  rw [← hC_def] at htr
  have hsq : Real.sqrt (∫ z, (G z - 1) ^ 2 ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint (t i)) ≤ η / C := by
    calc _ ≤ Real.sqrt ((η / C) ^ 2) := Real.sqrt_le_sqrt (hGi a)
      _ = η / C := Real.sqrt_sq (div_nonneg hη.le hC.le)
  have hL1 : (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (x' i) (t i)) ≤ η := by
    calc _ ≤ _ := htr
      _ ≤ C * (η / C) := mul_le_mul_of_nonneg_left hsq hC.le
      _ = η := mul_div_cancel₀ η hC.ne'
  have : IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (X i).time (x' i) (t i)) :=
    (X i).isKernel.isProbabilityMeasure_conjugate has hsT.le le_rfl (x' i)
  have hint : Integrable (fun z => |G z - 1|) (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)) :=
    (hGc.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGint : Integrable G (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (X i).time (x' i) (t i)) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, G z ∂_) ≤ 1 + η
  calc (∫ z, G z ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (x' i) (t i))
      ≤ ∫ z, (|G z - 1| + 1) ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (X i).time (x' i) (t i) :=
        integral_mono hGint (hint.add (integrable_const _)) (fun z => by
          have := le_abs_self (G z - 1)
          linarith)
    _ = (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (X i).time (x' i) (t i)) + 1 := by
        rw [integral_add hint (integrable_const _)]
        simp
    _ ≤ 1 + η := by linarith

/-- **(SM-2), proved** (the case `τ₀ = 2` of (Q-E)). -/
theorem weakBckwdsDevFarCoordPoleGradEnergy :
    WeakBckwdsDevFarCoordPoleGradEnergyStatement.{u} E :=
  weakBckwdsDevFarCoordPoleGradEnergy_of_age weakBckwdsDevFarPoleGradEnergyAge

/-- **The no-expansion far-coordinate second moment, proved** ((SM-1) and (SM-2)). -/
theorem weakBckwdsDevNoExpansionFarCoordSecondMoment :
    WeakBckwdsDevNoExpansionFarCoordSecondMomentStatement.{u} E :=
  weakBckwdsDevNoExpansionFarCoordSecondMoment_of_children weakBckwdsDevFarCoordPolePoincare
    weakBckwdsDevFarCoordPoleGradEnergy

/-- **(FC-M-Q), proved.** -/
theorem weakBckwdsDevStaticConeFarPoleSecondMoment :
    WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E :=
  weakBckwdsDevStaticConeFarPoleSecondMoment_of_age weakBckwdsDevFarPoleGradEnergyAge

/-- **FC, proved** (`weakBckwdsDevStaticConeFarCoord_of_secondMoment` over (FC-M-Q)). -/
theorem weakBckwdsDevStaticConeFarCoord :
    WeakBckwdsDevStaticConeFarCoordStatement.{u} E :=
  weakBckwdsDevStaticConeFarCoord_of_secondMoment weakBckwdsDevStaticConeFarPoleSecondMoment

end RicciFlow.Bamler.Structure
