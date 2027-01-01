/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisPoleSecondMomentProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof
import RicciFlow.Geometry.Metric.DiracMoment
import RicciFlow.Geometry.Metric.WassersteinMoments

/-! # (Q-1b): the gradient energy at a `W₁`-near pole, `σ` before the slice (J622)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion` (l.7258),
with `Prop_inheriting_bounds` (l.2586), `Prop_int_ealphaf` (l.2192) and
`Prop_properties_splitting_map` (l.3824).

The frozen target is J613's (Q-1b) `WeakBckwdsDevOffAxisPoleShiftedGradEnergyStatement`
(`WeakBckwdsDevOffAxisPoleSecondMomentProof.lean`). Route, with
`Lip = kernelProfileLipschitz n 1 (-1)` and `σ = 192 Lip² + 1`:

* `integral_abs_le_pole_l2_slice`: `weighted_kernel_measure_comparison_bound` at the `W₁` slice
  `r`, `s = r - σ`, `α₀ = 1/4`, `α₁ = 0`, `R = -1`, `L₀ = L₁ = 2/σ` (so `hsmall` reads
  `96 Lip² · 2/σ ≤ 1`), `D = 2 D₁ / √σ` (triangle inequality through `δ_w`), then
  Cauchy–Schwarz with the exponential moment `∫ e^{f/2} dν_{p,T; s} ≤ e^{(n + τ₀)/2}`;
* `WeakBckwdsRowHyps.eventually_scalar_ge_neg_age`: `R(tᵢ) ≥ -c` eventually, any `c > 0`
  (the universal barrier with `Dᵢ → ∞`), used at `c = 1/σ`;
* `eventually_nash_age` and `eventually_gram_l2_age` (J558) at the slices `tᵢ - σ`, ages in
  `[σ + 1, σ + 2]`, `τ₀ = σ + 2`; the window `[tᵢ - σ, Tᵢ]` lies in the splitting band since
  `Dᵢ → ∞` (eventually `Dᵢ ≥ σ + 2`).

Then `∫ |∇yₐ|² dν_{p,T'; tᵢ - σ} ≤ 1 + C √κ = 5/4` with `κ = (1/(4C))²`.

Closer: (OAy-2a) `weakBckwdsDevOffAxisPoleSecondMoment` over the proved (Q-1a).

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (FX), (WC1), (WC2), (PW-*), (K′),
(D), (D-K), (K1)/(K1-a), the CurvBall lemmas, hstar, hDevWA, any spine box or a statement
mentioning `hessTensorAt`.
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

/-! ## The pole transfer across a `W₁` slice -/

section PoleTransferSlice

variable {E₁ H M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NeZero (Module.finrank ℝ E₁)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₁ H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance instPoleTransferSliceMeas : MeasurableSpace M := borel M
private local instance instPoleTransferSliceBorel : BorelSpace M := ⟨rfl⟩

/-- The comparison coefficient of `integral_abs_le_pole_l2_slice` in dimension `n`. -/
def poleL2TransferConstantSlice (n : ℕ) (Y D₁ σ τ₀ : ℝ) : ℝ :=
  weightedKernelComparisonConstant n (1 / 4) 0 (-1) Y ((2 * D₁ / Real.sqrt σ).toNNReal : ℝ)
      ((2 / σ).toNNReal : ℝ) ((2 / σ).toNNReal : ℝ) *
    Real.sqrt (Real.exp (((n : ℝ) + τ₀) / 2))

theorem poleL2TransferConstantSlice_pos (n : ℕ) (Y D₁ σ τ₀ : ℝ) :
    0 < poleL2TransferConstantSlice n Y D₁ σ τ₀ :=
  mul_pos (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _)
    (Real.sqrt_pos.mpr (Real.exp_pos _))

/-- **Pole transfer across a `W₁` slice.** For poles `(p, T)` and `(q, T')`, `r ≤ T' ≤ T`,
`T - r ≤ 2`, whose time-`r` kernels both have first moment `≤ D₁` about a point `w`, and the
slice `s = r - σ` (`σ ≥ max 1 (192 Lip²)`) with `R(s) ≥ -1/σ`, `T - s ≤ τ₀` and
`𝒩_{p,T}(T - s) ≥ -Y`: `∫ |ψ| dν_{q,T'; s} ≤ C(n, Y, D₁, σ, τ₀) (∫ ψ² dν_{p,T; s})^{1/2}`. -/
theorem integral_abs_le_pole_l2_slice (Y D₁ : ℝ) {σ τ₀ : ℝ} (hσ1 : 1 ≤ σ)
    (hσL : 192 * (kernelProfileLipschitz (Module.finrank ℝ E₁) 1 (-1) : ℝ) ^ 2 ≤ σ)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s r T' T : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (has : a ≤ s) (hrs : r - s = σ) (hrT' : r ≤ T') (hT'T : T' ≤ T) (hTr : T - r ≤ 2)
    (hTs : T - s ≤ τ₀) (p q w : M)
    (hR : ∀ x, -1 / σ ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s T p)
    (hD₀ : ∫ z, (riemannianEDistOf (S.base.metric r) w z).toReal
      ∂conjugateKernelMeasure S.base.metric K T p r ≤ D₁)
    (hD₁ : ∫ z, (riemannianEDistOf (S.base.metric r) w z).toReal
      ∂conjugateKernelMeasure S.base.metric K T' q r ≤ D₁)
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K T' q s) ≤
      poleL2TransferConstantSlice (Module.finrank ℝ E₁) Y D₁ σ τ₀ *
        Real.sqrt (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K T p s) := by
  let g := S.base.metric
  let ν := conjugateKernelMeasure g K T p s
  let μ := conjugateKernelMeasure g K T' q s
  let f := kernelPotential g K s T p
  let w' := fun x => Real.exp ((1 / 4 : ℝ) * f x)
  set Dn : ℝ≥0 := (2 * D₁ / Real.sqrt σ).toNNReal with hDn_def
  set L : ℝ≥0 := (2 / σ).toNNReal with hL_def
  set C := weightedKernelComparisonConstant (Module.finrank ℝ E₁) (1 / 4) 0 (-1) Y Dn L L
    with hC_def
  have hσ0 : 0 < σ := by linarith only [hσ1]
  have hsr : s < r := by linarith only [hrs, hσ1]
  have hs0 : s < T := by linarith only [hsr, hrT', hT'T]
  have har : a ≤ r := has.trans hsr.le
  have hrT : r ≤ T := hrT'.trans hT'T
  have hL : (L : ℝ) = 2 / σ := Real.coe_toNNReal _ (by positivity)
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl p
  have hC : 0 < C := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hf : Continuous f := (kernelPotential_contMDiff hK has hs0 le_rfl p).continuous
  have hw : Continuous w' := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : M) : 0 ≤ w' x := Real.exp_nonneg _
  have hR' (x : M) : -1 / (r - s) ≤ metricScalarAt (g s) x := by
    rw [hrs]
    exact hR x
  have hLσ : (L : ℝ) * (r - s) = 2 := by
    rw [hL, hrs]
    field_simp
  have hW : (riemannianWassersteinOne (g r)
      (conjugateKernelProbability g K hK har hrT le_rfl p)
      (conjugateKernelProbability g K hK har hrT' hT'T q)).toReal ≤
        Dn * Real.sqrt (r - s) := by
    have htri := riemannianWassersteinOne_toReal_triangle (g r)
      (conjugateKernelProbability g K hK har hrT le_rfl p)
      (Measure.dirac w).toProbabilityMeasure
      (conjugateKernelProbability g K hK har hrT' hT'T q)
    rw [riemannianWassersteinOne_comm (g r) _ (Measure.dirac w).toProbabilityMeasure,
      riemannianWassersteinOne_dirac_toReal_eq_integral,
      riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
    simp only [coe_conjugateKernelProbability] at htri
    have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ0
    have hDn : 2 * D₁ ≤ Dn * Real.sqrt σ :=
      (div_le_iff₀ hsq).mp (Real.le_coe_toNNReal (2 * D₁ / Real.sqrt σ))
    rw [hrs]
    linarith only [htri, hD₀, hD₁, hDn]
  have hcomp := weighted_kernel_measure_comparison_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (-1) Y Dn L L (by
      rw [hL]
      calc _ = 192 * (kernelProfileLipschitz (Module.finrank ℝ E₁) 1 (-1) : ℝ) ^ 2 / σ := by
            ring
        _ ≤ 1 := div_le_one_of_le₀ hσL hσ0.le)
    S hS hK hg hflow hcarrier has hsr hrT hrT' le_rfl hT'T p q hR'
    (by rw [hLσ]; linarith only [hTr]) (by rw [hLσ]; linarith only [hTr, hT'T]) hW (Or.inl hN)
  have hdom : μ ≤ ENNReal.ofReal C • ν.withDensity (fun x => ENNReal.ofReal (w' x)) := by
    have hh := hcomp
    simp only [SolutionOn.family_metric, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      withDensity_const, one_smul] at hh
    convert! (postTransparency := .all) hh using 1
  let _ : IsFiniteMeasureOnCompacts ν := inferInstance
  have hiw : Integrable (fun x => |ψ x|) (ν.withDensity (fun x => ENNReal.ofReal (w' x))) := by
    apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal (by simp)).mpr
    have hi : Integrable (fun x => |ψ x| * w' x) ν := by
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
  have hsqrt (x : M) : Real.sqrt (Real.exp ((1 / 2 : ℝ) * f x)) = w' x := by
    apply (Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [Pi.pow_apply, Real.sqrt_sq_eq_abs, hsqrt] at hcs
  have hR1 (x : M) : (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x := by
    refine le_trans ?_ (hR x)
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ hσ1 hσ0.le
  have hexp := integral_exp_kernelPotential_le S hS hflow hg hK has hs0 le_rfl p
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) hR1
  have hexp3 : (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) ≤
      Real.exp (((Module.finrank ℝ E₁ : ℝ) + τ₀) / 2) := by
    apply hexp.trans
    apply Real.exp_le_exp.mpr
    linarith only [hTs]
  have hcs3 := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp3)
    (Real.sqrt_nonneg (∫ x, ψ x ^ 2 ∂ν)))
  have hcomm : (∫ x, w' x * |ψ x| ∂ν) = ∫ x, |ψ x| * w' x ∂ν := by
    congr 1
    funext x
    exact mul_comm _ _
  rw [hcomm] at hmeasure
  change (∫ x, |ψ x| ∂μ) ≤ _
  calc
    _ ≤ C * (∫ x, |ψ x| * w' x ∂ν) := hmeasure
    _ ≤ C * (Real.sqrt (∫ x, ψ x ^ 2 ∂ν) *
        Real.sqrt (Real.exp (((Module.finrank ℝ E₁ : ℝ) + τ₀) / 2))) :=
      mul_le_mul_of_nonneg_left hcs3 hC.le
    _ = _ := by rw [hC_def, hDn_def, hL_def, poleL2TransferConstantSlice]; ring

end PoleTransferSlice

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Scalar curvature `≥ -c` at the slices -/

section Rows

variable {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
  {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- **Scalar curvature `≥ -c` at the slices**, any `c > 0`. From the universal barrier
`R(tᵢ) > -n / (2 (tᵢ - (Tᵢ - Dᵢ)))` and `Dᵢ → ∞` (the `c = 1` case is
`eventually_scalar_ge_neg_one_age`). -/
theorem WeakBckwdsRowHyps.eventually_scalar_ge_neg_age
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hdim : Module.finrank ℝ E = n) (h2n : 2 ≤ n)
    {τ₀ c : ℝ} (hc : 0 < c) {t : ℕ → ℝ} (ht : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) τ₀) :
    ∀ᶠ i in atTop, ∀ x, -c ≤ metricScalarAt ((X i).data.S.base.metric (t i)) x := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2n
  have hnc : 0 < (n : ℝ) / (2 * c) := div_pos (by linarith) (by linarith)
  filter_upwards [h.window_tendsto.eventually_ge_atTop (τ₀ + n / (2 * c))] with i hi x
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
  have hA : (n : ℝ) / (2 * c) ≤ t i - ((X i).time - D i) := by linarith
  have hA' := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * c)).mp hA
  have hpos : 0 < 2 * (t i - ((X i).time - D i)) := by linarith
  have hq : (n : ℝ) / (2 * (t i - ((X i).time - D i))) ≤ c := by
    rw [div_le_iff₀ hpos]
    linarith
  have hle : -c ≤ -(n : ℝ) / (2 * (t i - ((X i).time - D i))) := by
    rw [neg_div]
    linarith
  exact hle.trans hlow.le

end Rows

/-! ## (Q-1b) -/

/-- **(Q-1b), proved.** `Lip = kernelProfileLipschitz n 1 (-1)`, `σ = 192 Lip² + 1`,
`C = poleL2TransferConstantSlice n (Y + (n/2) log (σ + 2)²) D₁ σ (σ + 2)`, `κ = (1/(4C))²`:
`∫ |∇yₐ|² dν_{p,T'; tᵢ - σ} ≤ 1 + ∫ ||∇yₐ|² - 1| dν_{p,T'; tᵢ - σ} ≤ 1 + C √κ = 5/4`. -/
theorem weakBckwdsDevOffAxisPoleShiftedGradEnergy :
    WeakBckwdsDevOffAxisPoleShiftedGradEnergyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht D₁
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set Lip : ℝ := (kernelProfileLipschitz (Module.finrank ℝ E) 1 (-1) : ℝ) with hLip_def
  set σ : ℝ := 192 * Lip ^ 2 + 1 with hσ_def
  have hσL : 192 * Lip ^ 2 ≤ σ := by linarith
  have hσ1 : 1 ≤ σ := by nlinarith [sq_nonneg Lip]
  refine ⟨σ, by linarith, ?_⟩
  have hts : ∀ i, (X i).time - (t i - σ) ∈ Icc (1 : ℝ) (σ + 2) := fun i =>
    ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
  set Y' : ℝ := Y + (n : ℝ) / 2 * Real.log ((σ + 2) ^ 2) with hY'_def
  set C : ℝ := poleL2TransferConstantSlice (Module.finrank ℝ E) Y' D₁ σ (σ + 2) with hC_def
  have hC : 0 < C := poleL2TransferConstantSlice_pos _ _ _ _ _
  filter_upwards [h.eventually_scalar_ge_neg_age hdim h2n (c := 1 / σ) (by positivity) hts,
    h.eventually_nash_age hdim h2n hts,
    h.eventually_gram_l2_age (by linarith) hts (κ := (1 / (4 * C)) ^ 2) (by positivity),
    h.window_tendsto.eventually_ge_atTop (σ + 2)] with i hRi hNi hGi hDi
  intro p q T' htT' hT'T hq1 hq2 a
  have h1 := (ht i).1
  have h2 := (ht i).2
  have hks := h.kernel_start i
  have hreg := h.regular i
  have has : (X i).kernelStart ≤ t i - σ := by linarith
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart
      (X i).time := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.carrier :=
    hreg.trans (X i).domain.regular_subset
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i a (t i - σ)) := contMDiffOn_univ.mp
    ((h.smooth i a).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨by linarith, by linarith⟩, mem_univ x⟩))
  set G : (X i).data.M → ℝ := fun z => ((X i).data.S.base.metric (t i - σ)).inner z
    (gradientFun ((X i).data.S.base.metric (t i - σ)) (y i a (t i - σ)) z)
    (gradientFun ((X i).data.S.base.metric (t i - σ)) (y i a (t i - σ)) z)
  have hGc : Continuous G :=
    (RicciFlow.Geometry.Operator.contMDiff_gradient_pairing _ hf hf).continuous
  have hRi' : ∀ x, -1 / σ ≤ metricScalarAt ((X i).data.S.base.metric (t i - σ)) x := by
    intro x
    rw [neg_div]
    exact hRi x
  have htr := integral_abs_le_pole_l2_slice Y' D₁ (τ₀ := σ + 2) hσ1 hσL (X i).data.S
    (X i).data.isSolution
    (X i).isKernel hg hflow hcar has (by ring) htT'.le hT'T (by linarith) (by linarith)
    (X i).data.basepoint p q hRi' hNi hq1 hq2 (fun z => G z - 1) (hGc.sub continuous_const)
  rw [← hC_def] at htr
  have hsq : Real.sqrt (∫ z, (G z - 1) ^ 2 ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint (t i - σ)) ≤ 1 / (4 * C) := by
    calc _ ≤ Real.sqrt ((1 / (4 * C)) ^ 2) := Real.sqrt_le_sqrt (hGi a)
      _ = 1 / (4 * C) := Real.sqrt_sq (by positivity)
  have hL1 : (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      T' p (t i - σ)) ≤ 1 / 4 := by
    calc _ ≤ _ := htr
      _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hsq hC.le
      _ = 1 / 4 := by field_simp
  have : IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      T' p (t i - σ)) :=
    (X i).isKernel.isProbabilityMeasure_conjugate has (by linarith) hT'T p
  have hint : Integrable (fun z => |G z - 1|) (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel T' p (t i - σ)) :=
    (hGc.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGint : Integrable G (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel T' p (t i - σ)) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, G z ∂_) ≤ 5 / 4
  calc (∫ z, G z ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel T' p
        (t i - σ))
      ≤ ∫ z, (|G z - 1| + 1) ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        T' p (t i - σ) :=
        integral_mono hGint (hint.add (integrable_const _)) (fun z => by
          have := le_abs_self (G z - 1)
          linarith)
    _ = (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        T' p (t i - σ)) + 1 := by
        rw [integral_add hint (integrable_const _)]
        simp
    _ ≤ 5 / 4 := by linarith

/-- **(OAy-2a), proved** over the proved (Q-1a) `weakBckwdsDevPoleGradEnergyAntitone` and
(Q-1b) `weakBckwdsDevOffAxisPoleShiftedGradEnergy`. -/
theorem weakBckwdsDevOffAxisPoleSecondMoment :
    WeakBckwdsDevOffAxisPoleSecondMomentStatement.{u} E :=
  weakBckwdsDevOffAxisPoleSecondMoment_of_children weakBckwdsDevPoleGradEnergyAntitone
    weakBckwdsDevOffAxisPoleShiftedGradEnergy

end RicciFlow.Bamler.Structure
