/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCoordKernelLocationLipProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisPoleDriftProof
import RicciFlow.Analysis.Heat.Evolving.GradientComparison

/-! # (lip-G) the slice gradient bound near a concentrated pole (job J579)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7262–7276, step (iii); `Prop_inheriting_bounds` (l.2586),
`Prop_properties_splitting_map` (l.3824).

The frozen target is J570's (lip-G) `WeakBckwdsDevFarSliceGradBoundStatement`
(`WeakBckwdsDevFarCoordKernelLocationLipProof.lean`). Route, with the slice `sᵢ = tᵢ - 1`:

* (G-1) `integral_weakBckwdsDevDist_le_of_concentration`: `∫ d_{tᵢ}(w, ·) dν_{xᵢ,Tᵢ; tᵢ}
  ≤ d_{Tᵢ}(xᵢ, x'ᵢ) + C₁ + d_{tᵢ}(w, x'ᵢ)` (J567's `W₁`-monotonicity lemma
  `integral_weakBckwdsDevDist_base_le_pole_add` and the concentration at `h = d_{tᵢ}(w, ·)`);
  this is `d_{W₁}^{g_{tᵢ}}(ν_{xᵢ,Tᵢ; tᵢ}, δ_w) ≤ R + C₁ + ρ`.
* (G-2) `integral_abs_le_pole_l2_shift`: the pole transfer of J558's (Q-E)
  (`integral_abs_le_pole_l2_age`) with the second pole at the earlier time `(w, tᵢ)`:
  `weighted_kernel_measure_comparison_bound` at `r = tᵢ`, `L₀ = 2`, `L₁ = 0`, then
  Cauchy–Schwarz and the exponential moment. With the Gram `L²` error at `(xᵢ, Tᵢ)`
  (`WeakBckwdsRowHyps.eventually_gram_l2_age`, `τ₀ = 3`) it gives
  `∫ |∇yₐ|²(·, sᵢ) dν_{w,tᵢ; sᵢ} ≤ 1 + 3`.
* (G-3) `gradSq_le_integral_of_heat`: `□|∇yₐ|² ≤ 0` (Bochner under Ricci flow,
  `heat_gradient_sq_subsolution_of_superRicci`) and `subsolution_le_kernelEvolution` give
  `|∇yₐ|²(w, tᵢ) ≤ ∫ |∇yₐ|²(·, sᵢ) dν_{w,tᵢ; sᵢ}`.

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
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (G-2) The pole transfer to an earlier pole -/

section PoleTransferShift

variable {E₁ H M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [NeZero (Module.finrank ℝ E₁)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₁ H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance instPoleTransferShiftMeas : MeasurableSpace M := borel M
private local instance instPoleTransferShiftBorel : BorelSpace M := ⟨rfl⟩

/-- The comparison coefficient of `integral_abs_le_pole_l2_shift` in dimension `n`. -/
def poleL2TransferConstantShift (n : ℕ) (Y : ℝ) (D : ℝ≥0) : ℝ :=
  weightedKernelComparisonConstant n (1 / 4) 0 (-1) Y D 2 0 *
    Real.sqrt (Real.exp (((n : ℝ) + 3) / 2))

theorem poleL2TransferConstantShift_pos (n : ℕ) (Y : ℝ) (D : ℝ≥0) :
    0 < poleL2TransferConstantShift n Y D :=
  mul_pos (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _)
    (Real.sqrt_pos.mpr (Real.exp_pos _))

/-- **(G-2) Pole transfer to an earlier pole.** For a pole `(p, T)`, an earlier pole `(q, t)`
with `T - t ≤ 2` and `∫ d_t(q, ·) dν_{p,T; t} ≤ D`, and the slice `s = t - 1` with `R(s) ≥ -1`
and `𝒩_{p,T}(T - s) ≥ -Y`:
`∫ |ψ| dν_{q,t; s} ≤ C(n, Y, D) (∫ ψ² dν_{p,T; s})^{1/2}`. The port of
`integral_abs_le_pole_l2_age` with `weighted_kernel_measure_comparison_bound` at `r = t`. -/
theorem integral_abs_le_pole_l2_shift (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a s t T : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (has : a ≤ s) (hst : t - s = 1) (htT : t ≤ T) (hTt : T - t ≤ 2) (p q : M)
    (hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt (S.base.metric s) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s T p)
    (hD : ∫ z, (riemannianEDistOf (S.base.metric t) q z).toReal
      ∂conjugateKernelMeasure S.base.metric K T p t ≤ D)
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K t q s) ≤
      poleL2TransferConstantShift (Module.finrank ℝ E₁) Y D *
        Real.sqrt (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K T p s) := by
  let g := S.base.metric
  let ν := conjugateKernelMeasure g K T p s
  let μ := conjugateKernelMeasure g K t q s
  let f := kernelPotential g K s T p
  let w := fun x => Real.exp ((1 / 4 : ℝ) * f x)
  let C := weightedKernelComparisonConstant (Module.finrank ℝ E₁) (1 / 4) 0 (-1) Y D 2 0
  have hst' : s < t := by linarith only [hst]
  have hs0 : s < T := hst'.trans_le htT
  have hat : a ≤ t := has.trans hst'.le
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hs0.le le_rfl p
  have hC : 0 < C := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hf : Continuous f := (kernelPotential_contMDiff hK has hs0 le_rfl p).continuous
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hw0 (x : M) : 0 ≤ w x := Real.exp_nonneg _
  have hR' (x : M) : -1 / (t - s) ≤ metricScalarAt (g s) x := by
    rw [hst, div_one]
    exact hR x
  have hW : (riemannianWassersteinOne (g t)
      (conjugateKernelProbability g K hK hat htT le_rfl p)
      (conjugateKernelProbability g K hK hat le_rfl htT q)).toReal ≤
        D * Real.sqrt (t - s) := by
    rw [conjugateKernelProbability_self, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_toReal_eq_integral, hst, Real.sqrt_one, mul_one]
    simpa only [coe_conjugateKernelProbability] using hD
  have hcomp := weighted_kernel_measure_comparison_bound
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (-1) Y D 2 0 (by simp) S hS hK hg hflow hcarrier has hst'
    htT le_rfl le_rfl htT p q hR' (by rw [hst]; push_cast; linarith only [hTt])
    (by simp) hW (Or.inl hN)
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
      Real.exp (((Module.finrank ℝ E₁ : ℝ) + 3) / 2) := by
    apply hexp.trans
    apply Real.exp_le_exp.mpr
    linarith only [hst, hTt]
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
        Real.sqrt (Real.exp (((Module.finrank ℝ E₁ : ℝ) + 3) / 2))) :=
      mul_le_mul_of_nonneg_left hcs3 hC.le
    _ = _ := by dsimp only [poleL2TransferConstantShift, C]; ring

end PoleTransferShift

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (G-1) The `W₁` distance to the earlier pole -/

/-- **(G-1)** For `kernelStart ≤ t ≤ T` and a point `x'` whose kernel is `C₁`-concentrated at
the slice `t`: `∫ d_t(w, ·) dν_{x,T; t} ≤ d_T(x, x') + C₁ + d_t(w, x')` (J567's
`integral_weakBckwdsDevDist_base_le_pole_add` and the concentration at `h = d_t(w, ·)`). -/
theorem integral_weakBckwdsDevDist_le_of_concentration (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {t : ℝ}
    (hat : X.kernelStart ≤ t) (htT : t ≤ X.time) (x' w : X.data.M) (C₁ : ℝ)
    (hconc : ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X t a b) →
      ∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' t) ≤
        h x' + C₁) :
    ∫ z, weakBckwdsDevDist X t w z
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t) ≤
      weakBckwdsDevDist X X.time X.data.basepoint x' + C₁ + weakBckwdsDevDist X t w x' := by
  have h1 := integral_weakBckwdsDevDist_base_le_pole_add X hreg hat htT x' w
  have hlip : ∀ a b, |weakBckwdsDevDist X t w a - weakBckwdsDevDist X t w b| ≤
      weakBckwdsDevDist X t a b := by
    intro a b
    have hab := ENNReal.toReal_le_add
      (DifferentialGeometry.riemannianEDistOf_triangle (X.data.S.base.metric t) w a b)
      (DifferentialGeometry.riemannianEDistOf_ne_top _ w a)
      (DifferentialGeometry.riemannianEDistOf_ne_top _ a b)
    have hba := ENNReal.toReal_le_add
      (DifferentialGeometry.riemannianEDistOf_triangle (X.data.S.base.metric t) w b a)
      (DifferentialGeometry.riemannianEDistOf_ne_top _ w b)
      (DifferentialGeometry.riemannianEDistOf_ne_top _ b a)
    rw [DifferentialGeometry.riemannianEDistOf_comm (X.data.S.base.metric t) b a] at hba
    unfold weakBckwdsDevDist
    rw [abs_le]
    constructor <;> linarith
  have h2 := hconc _ hlip
  linarith

/-! ## (G-3) The gradient bound from `□|∇y|² ≤ 0` -/

/-- **(G-3) One-row subsolution bound.** On a row with regular kernel slab, a function `u`
smooth on `[a, T] × M` solving the heat equation there satisfies, for `a ≤ s < t ≤ T`,
`|∇u|²(w, t) ≤ ∫ |∇u|²(·, s) dν_{w,t; s}` (Bochner under Ricci flow, `□|∇u|² ≤ 0`, and the
kernel's comparison `subsolution_le_kernelEvolution`). -/
theorem gradSq_le_integral_of_heat (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {a s t : ℝ}
    (hak : X.kernelStart ≤ a) (has : a ≤ s) (hst : s < t) (htT : t ≤ X.time)
    (u : ℝ → X.data.M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc a X.time ×ˢ univ))
    (hheat : ∀ r ∈ Icc a X.time, ∀ x, HasDerivWithinAt (fun q => u q x)
      (sliceLaplacian X.data.S.base.metric r (u r) x) (Icc a X.time) r)
    (w : X.data.M) :
    (X.data.S.base.metric t).inner w (gradientFun (X.data.S.base.metric t) (u t) w)
        (gradientFun (X.data.S.base.metric t) (u t) w) ≤
      ∫ z, (X.data.S.base.metric s).inner z (gradientFun (X.data.S.base.metric s) (u s) z)
        (gradientFun (X.data.S.base.metric s) (u s) z)
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t w s) := by
  set g := X.data.S.base.metric with hg_def
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hks : X.kernelStart ≤ s := hak.trans has
  have hSR : ∀ v ∈ Ioo s t, ∀ (p : X.data.M) (V : TangentSpace 𝓘(ℝ, E) p),
      -2 * ricciTensor (g v) p V V ≤ deriv (fun q => (g q).inner p V V) v := by
    intro v hv p V
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨v, hreg' ⟨hks.trans_lt hv.1, hv.2.trans_le htT⟩⟩ p V V).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hui : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo s t ×ˢ univ) :=
    hu.mono (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htT⟩, hp.2⟩)
  have hforward : ∀ r ∈ Ioo s t, ∀ y : X.data.M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r := by
    intro r hr y
    exact (hheat r ⟨has.trans hr.1.le, hr.2.le.trans htT⟩ y).hasDerivAt
      (Icc_mem_nhds (has.trans_lt hr.1) (hr.2.trans_le htT))
  have hle := subsolution_le_kernelEvolution X.isKernel hg hks hst htT
    (fun q y => (g q).inner y (gradientFun (g q) (u q) y) (gradientFun (g q) (u q) y))
    (gradSq_joint g isOpen_Ioo
      (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc X.kernelStart X.time)
        hg.contMDiffOn α i j).mono
          (fun p hp => ⟨⟨hks.trans hp.1.1.le, hp.1.2.le.trans htT⟩, hp.2⟩)) _ hui)
    (gradient_norm_sq_continuousOn_family g
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨hks.trans hp.1.1, hp.1.2.trans htT⟩, hp.2⟩)) _
      (hu.mono (fun p hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htT⟩, hp.2⟩)))
    (fun r hr y => heat_gradient_sq_subsolution_of_superRicci hg hks htT u hui hr
      (hforward r hr) (hSR r hr) y) w
  rwa [X.isKernel.kernelEvolution_eq_integral hks hst.le htT] at hle

/-! ## (lip-G) -/

/-- **(lip-G), proved.** With `sᵢ = tᵢ - 1`, `D = (R + C₁ + ρ)⁺`, `C` the shifted transfer
constant at entropy `Y + (n/2) log 9` and `κ = (3 / C)²`:
`|∇yₐ|²(w, tᵢ) ≤ ∫ |∇yₐ|²(·, sᵢ) dν_{w,tᵢ; sᵢ} ≤ 1 + C √κ = 4`. -/
theorem weakBckwdsDevFarSliceGradBound :
    WeakBckwdsDevFarSliceGradBoundStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht R C₁ x' hx' ρ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hts : ∀ i, (X i).time - (t i - 1) ∈ Icc (1 : ℝ) 3 := fun i =>
    ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
  set Y' : ℝ := Y + (n : ℝ) / 2 * Real.log ((3 : ℝ) ^ 2)
  set Dc : ℝ≥0 := (R + C₁ + ρ).toNNReal
  set C : ℝ := poleL2TransferConstantShift (Module.finrank ℝ E) Y' Dc with hC_def
  have hC : 0 < C := poleL2TransferConstantShift_pos _ _ _
  filter_upwards [hrows.eventually_scalar_ge_neg_one_age hdim h2n hts,
    hrows.eventually_nash_age hdim h2n hts,
    hrows.eventually_gram_l2_age (by norm_num) hts (κ := (3 / C) ^ 2) (by positivity), hx',
    hrows.window_tendsto.eventually_ge_atTop 4] with i hRi hNi hGi hxi hDi a w hw
  have h1 := (ht i).1
  have h2 := (ht i).2
  have hks := hrows.kernel_start i
  have hreg := hrows.regular i
  have hat : (X i).kernelStart ≤ t i := by linarith
  have htT : t i ≤ (X i).time := by linarith
  have has : (X i).kernelStart ≤ t i - 1 := by linarith
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart
      (X i).time := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.carrier :=
    hreg.trans (X i).domain.regular_subset
  -- (G-3) the subsolution bound at the slice `tᵢ - 1`
  have h3 := gradSq_le_integral_of_heat (X i) hreg (a := (X i).time - D i) (by linarith)
    (by linarith) (by linarith : t i - 1 < t i) htT (y i a) (hrows.smooth i a)
    (hrows.heat i a) w
  refine h3.trans ?_
  -- (G-1) the `W₁` distance to the earlier pole
  have hW1 := integral_weakBckwdsDevDist_le_of_concentration (X i) hreg hat htT (x' i) w C₁
    hxi.2
  have hww : weakBckwdsDevDist (X i) (t i) w (x' i) < ρ := by
    unfold weakBckwdsDevDist
    rw [DifferentialGeometry.riemannianEDistOf_comm]
    exact hw
  have hD : ∫ z, (riemannianEDistOf ((X i).data.S.base.metric (t i)) w z).toReal
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) ≤ (Dc : ℝ) := by
    refine hW1.trans ?_
    refine le_trans ?_ (Real.le_coe_toNNReal (R + C₁ + ρ))
    linarith [hxi.1]
  -- (G-2) the pole transfer and the Gram `L²` error
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i a (t i - 1)) := contMDiffOn_univ.mp
    ((hrows.smooth i a).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨⟨by linarith, by linarith⟩, mem_univ x⟩))
  set G : (X i).data.M → ℝ := fun z => ((X i).data.S.base.metric (t i - 1)).inner z
    (gradientFun ((X i).data.S.base.metric (t i - 1)) (y i a (t i - 1)) z)
    (gradientFun ((X i).data.S.base.metric (t i - 1)) (y i a (t i - 1)) z)
  have hGc : Continuous G :=
    (RicciFlow.Geometry.Operator.contMDiff_gradient_pairing _ hf hf).continuous
  have htr := integral_abs_le_pole_l2_shift Y' Dc (X i).data.S (X i).data.isSolution
    (X i).isKernel hg hflow hcar has (by ring) htT (by linarith) (X i).data.basepoint w hRi
    hNi hD (fun z => G z - 1) (hGc.sub continuous_const)
  rw [← hC_def] at htr
  have hsq : Real.sqrt (∫ z, (G z - 1) ^ 2 ∂conjugateKernelMeasure (X i).data.S.base.metric
      (X i).kernel (X i).time (X i).data.basepoint (t i - 1)) ≤ 3 / C := by
    calc _ ≤ Real.sqrt ((3 / C) ^ 2) := Real.sqrt_le_sqrt (hGi a)
      _ = 3 / C := Real.sqrt_sq (div_nonneg (by norm_num) hC.le)
  have hL1 : (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (t i) w (t i - 1)) ≤ 3 := by
    calc _ ≤ _ := htr
      _ ≤ C * (3 / C) := mul_le_mul_of_nonneg_left hsq hC.le
      _ = 3 := mul_div_cancel₀ 3 hC.ne'
  have : IsProbabilityMeasure (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
      (t i) w (t i - 1)) :=
    (X i).isKernel.isProbabilityMeasure_conjugate has (by linarith) htT w
  have hint : Integrable (fun z => |G z - 1|) (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (t i) w (t i - 1)) :=
    (hGc.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGint : Integrable G (conjugateKernelMeasure
      (X i).data.S.base.metric (X i).kernel (t i) w (t i - 1)) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, G z ∂_) ≤ 4
  calc (∫ z, G z ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) w
        (t i - 1))
      ≤ ∫ z, (|G z - 1| + 1) ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (t i) w (t i - 1) :=
        integral_mono hGint (hint.add (integrable_const _)) (fun z => by
          have := le_abs_self (G z - 1)
          linarith)
    _ = (∫ z, |G z - 1| ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (t i) w (t i - 1)) + 1 := by
        rw [integral_add hint (integrable_const _)]
        simp
    _ ≤ 4 := by linarith

/-- **hFarCoord over (WC-x′) and (lip-I)** ((lip-G) is the proved
`weakBckwdsDevFarSliceGradBound`). -/
theorem weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI
    (hcurv : WeakBckwdsDevFarWorldlineCurvStatement.{u} E)
    (hlipI : RiemannianLocalLipOfGradBoundStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E :=
  weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_sliceGrad hcurv
    weakBckwdsDevFarSliceGradBound hlipI

end RicciFlow.Bamler.Structure
