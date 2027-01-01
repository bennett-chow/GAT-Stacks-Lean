/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassGram
import RicciFlow.Bamler.Structure.OriginalMacroHessianCharge
import RicciFlow.Bamler.Entropy.KernelPotentialGradientEnergy
import RicciFlow.Bamler.Structure.SelfsimilarScalarCurvature

/-! # Good derivative-load times on late rows

Proof of `ClosedRowDerivativeLoadGoodTimesStatement`. The Hessian energy of
each strong coordinate on `[-2,-1]` is at most `3δ/2` (Bochner monotonicity,
`IsStrongSplittingMap.hessian_energy_le`), so Markov in time leaves times of
measure at least `7/8` with each Hessian energy below `2`. The scalar lower
bound `R ≥ -1/2` on the long slab and the potential-gradient energy bound give
`∫ |∇ f|² dν_t ≤ 5/2` at every time of `[-2,-1]`. With `√h ≤ 1 + h`, the
derivative load has conjugate integral at most `11` at the good times.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Integral
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M :=
  borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- `√h ≤ 1 + h` for `h ≥ 0`. -/
theorem sqrt_le_one_add {h : ℝ} (hh : 0 ≤ h) : Real.sqrt h ≤ 1 + h := by
  nlinarith [Real.sq_sqrt hh, Real.sqrt_nonneg h]

section Row
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Good derivative-load times of one row with `δ ≤ 1/16`. -/
theorem closedRow_load_good_times (hdim : Module.finrank ℝ E = 4)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ16 : δ ≤ 1 / 16) (hstart : X.kernelStart ≤ splittingStart 0 δ 1)
    (hreg : Icc X.kernelStart 0 ⊆ X.domain.regular) {y : Fin 2 → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y) :
    ∃ G ⊆ Ioo (-2 : ℝ) (-1), volume (Ioo (-2 : ℝ) (-1) \ G) ≤ ENNReal.ofReal (1 / 8) ∧
      ∀ t ∈ G, ∫⁻ x, closedRowDerivativeLoad X y t x ∂closedRowConjugate X t ≤
        ((11 : ℝ≥0) : ℝ≥0∞) := by
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set g := X.data.S.base.metric
  set a := X.kernelStart
  set p := X.data.basepoint
  set ν := fun t => closedRowConjugate X t
  have hK : IsEvolvingHeatKernel g a 0 X.kernel := ClosedUnitRicciSource.isKernel_zero htime
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hinv : 16 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ16]
  have ha16 : a ≤ -16 := by
    have hh := hstart
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  set D := Icc (-2 : ℝ) (-1)
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha16, ht.1], by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ16]
  have hband : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ Icc a 0 := by
    intro t ht
    refine ⟨hstart.trans ht.1, ht.2.trans ?_⟩
    simp only [splittingEnd, one_pow, mul_one, zero_sub]; linarith
  have hcar : Icc a 0 ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  set H : Fin 2 → ℝ → X.data.M → ℝ :=
    fun b t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y b t) x)
  have hHc : ∀ b, ContinuousOn (Function.uncurry (H b)) (D ×ˢ univ) := fun b =>
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc (by norm_num))
      hmetric (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hDtime.trans hcar))
      (y b) ((hy.smooth b).mono (prod_mono hsub Subset.rfl))
  set HI : Fin 2 → ℝ → ℝ := fun b t => ∫ x, H b t x ∂ν t
  have hHI : ∀ b, ContinuousOn (HI b) D := fun b =>
    hK.continuousOn_conjugate_moving_integral hg (by linarith only [ha16]) le_rfl p hDtime
      (H b) (hHc b)
  have hHI0 : ∀ b t, 0 ≤ HI b t := fun b t =>
    integral_nonneg fun x => normSq0S_nonneg _ _ _ _
  have hen : ∀ b, ∫ t in (-2 : ℝ)..(-1), HI b t ≤ 3 / 32 := by
    intro b
    have he := hy.hessian_energy_le X.data.isSolution hK hg hstart le_rfl
      (Ioo_subset_Icc_self.trans (hband.trans hreg)) (hband.trans hcar)
      ⟨hδ, by linarith only [hδ16]⟩ one_pos
      (show splittingStart 0 δ 1 < -2 by
        simp only [splittingStart, one_pow, mul_one, zero_sub]; linarith only [hinv])
      (by norm_num : (-2 : ℝ) ≤ -1)
      (show (-1 : ℝ) < splittingEnd 0 δ 1 by
        simp only [splittingEnd, one_pow, mul_one, zero_sub]; linarith only [hδ16]) b
    have h1 : δ * 1 ^ 2 / (-2 - splittingStart 0 δ 1) ≤ δ := by
      apply div_le_of_le_mul₀ (by simp only [splittingStart]; linarith only [hinv]) hδ.le
      simp only [splittingStart, one_pow, mul_one, zero_sub]
      nlinarith only [hinv, hδ]
    have h2 : δ * 1 ^ 2 / (splittingEnd 0 δ 1 - -1) ≤ 2 * δ := by
      apply div_le_of_le_mul₀ (by simp only [splittingEnd]; linarith only [hδ16]) (by positivity)
      simp only [splittingEnd, one_pow, mul_one, zero_sub]
      nlinarith only [hδ16, hδ]
    exact he.trans (by linarith only [h1, h2, hδ16])
  have hlint : ∀ b, ∫⁻ t in Ioo (-2 : ℝ) (-1), ENNReal.ofReal (HI b t) ≤
      ENNReal.ofReal (3 / 32) := by
    intro b
    have hint : IntegrableOn (HI b) (Ioo (-2 : ℝ) (-1)) :=
      ((hHI b).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => hHI0 b t)]
    apply ENNReal.ofReal_le_ofReal
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact hen b
  have hM : ∀ b, volume ({t | 2 ≤ HI b t} ∩ Ioo (-2 : ℝ) (-1)) ≤
      ENNReal.ofReal (3 / 32 / 2) := fun b =>
    volume_ge_inter_Ioo_le (hHI b) (by norm_num) (hlint b)
  refine ⟨{t | t ∈ Ioo (-2 : ℝ) (-1) ∧ ∀ b, HI b t < 2}, fun t ht => ht.1, ?_, ?_⟩
  · have hcov : Ioo (-2 : ℝ) (-1) \ {t | t ∈ Ioo (-2 : ℝ) (-1) ∧ ∀ b, HI b t < 2} ⊆
        ({t | 2 ≤ HI 0 t} ∩ Ioo (-2 : ℝ) (-1)) ∪ ({t | 2 ≤ HI 1 t} ∩ Ioo (-2 : ℝ) (-1)) := by
      rintro t ⟨ht, hnot⟩
      have : ∃ b, 2 ≤ HI b t := by
        by_contra hcon
        simp only [not_exists, not_le] at hcon
        exact hnot ⟨ht, hcon⟩
      rw [Fin.exists_fin_two] at this
      rcases this with h | h
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr ⟨h, ht⟩
    calc _ ≤ _ := measure_mono hcov
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (3 / 32 / 2) + ENNReal.ofReal (3 / 32 / 2) := add_le_add (hM 0) (hM 1)
      _ ≤ ENNReal.ofReal (1 / 8) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rintro t ⟨ht, htH⟩
    have htD : t ∈ D := Ioo_subset_Icc_self ht
    have hprob : IsProbabilityMeasure (ν t) :=
      closedRowConjugate_isProbability htime hstart (hsub htD) hδ
    have hat : a ≤ t := (hDtime htD).1
    have ht0 : t < 0 := by linarith only [ht.2]
    have hR : ∀ x, -(1 / 2 : ℝ) ≤ metricScalarAt (g t) x := by
      intro x
      have := scalar_lower_bound_on_selfsimilar_band X.data.S X.data.isSolution
        (Ioo_subset_Icc_self.trans hreg) hcar hstart hδ (by norm_num : (0 : ℝ) < 1 / 2)
        one_pos (by rw [hdim]; norm_num; linarith only [hδ16])
        (t := t) (by
          simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
          constructor <;> norm_num <;> linarith only [ht.1, ht.2]) x
      simpa using this
    have hGF := kernelPotential_gradient_energy_le X.data.S X.data.isSolution hK hg hat ht0
      le_rfl (Ioo_subset_Icc_self.trans hreg) hcar p hR
    set gf := fun x => normGradSqFun (g t) (kernelPotential g X.kernel t 0 p) x
    have hgfc : Continuous gf :=
      normGradSqFun_continuous (g t) (kernelPotential_contMDiff hK hat ht0 le_rfl p)
    have hGF' : ∫ x, gf x ∂ν t ≤ 5 / 2 := by
      refine hGF.trans ?_
      rw [hdim]
      have : (4 : ℝ) / (2 * (0 - t)) ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [ht0])]; linarith only [ht.2]
      push_cast
      linarith only [this]
    have hHt : ∀ b, Continuous (H b t) := fun b =>
      continuousOn_univ.mp (ContinuousOn.uncurry_left t htD (hHc b))
    have hintg : ∀ φ : X.data.M → ℝ, Continuous φ → Integrable φ (ν t) := fun φ hφ =>
      hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x, closedRowDerivativeLoad X y t x ≤
        4 + ENNReal.ofReal (H 0 t x) + ENNReal.ofReal (H 1 t x) + ENNReal.ofReal (gf x) := by
      intro x
      have hs : ∀ h : ℝ, 0 ≤ h → ENNReal.ofReal (Real.sqrt h) ≤ 1 + ENNReal.ofReal h := by
        intro h hh
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hh]
        exact ENNReal.ofReal_le_ofReal (sqrt_le_one_add hh)
      unfold closedRowDerivativeLoad
      rw [Fin.sum_univ_two]
      have h0 := hs _ (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (y 0 t) x))
      have h1 := hs _ (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (y 1 t) x))
      have h2 := hs _ (normGradSqFun_nonneg (g t) (kernelPotential g X.kernel t 0 p) x)
      calc _ ≤ 1 + ((1 + ENNReal.ofReal (H 0 t x)) + (1 + ENNReal.ofReal (H 1 t x))) +
            (1 + ENNReal.ofReal (gf x)) := by gcongr
        _ = 4 + ENNReal.ofReal (H 0 t x) + ENNReal.ofReal (H 1 t x) +
            ENNReal.ofReal (gf x) := by ring
    have hlo : ∀ φ : X.data.M → ℝ, Continuous φ → (∀ x, 0 ≤ φ x) →
        ∫⁻ x, ENNReal.ofReal (φ x) ∂ν t = ENNReal.ofReal (∫ x, φ x ∂ν t) := fun φ hφ h0 =>
      (ofReal_integral_eq_lintegral_ofReal (hintg φ hφ) (ae_of_all _ h0)).symm
    have hm : ∀ φ : X.data.M → ℝ, Continuous φ →
        Measurable fun x => ENNReal.ofReal (φ x) := fun φ hφ =>
      ENNReal.measurable_ofReal.comp hφ.measurable
    calc ∫⁻ x, closedRowDerivativeLoad X y t x ∂ν t
        ≤ ∫⁻ x, (4 + ENNReal.ofReal (H 0 t x) + ENNReal.ofReal (H 1 t x) +
            ENNReal.ofReal (gf x)) ∂ν t := lintegral_mono hpt
      _ = 4 + ENNReal.ofReal (HI 0 t) + ENNReal.ofReal (HI 1 t) +
            ENNReal.ofReal (∫ x, gf x ∂ν t) := by
        rw [lintegral_add_left (f := fun x => 4 + ENNReal.ofReal (H 0 t x) +
            ENNReal.ofReal (H 1 t x)) ((measurable_const.add (hm _ (hHt 0))).add (hm _ (hHt 1))),
          lintegral_add_left (f := fun x => 4 + ENNReal.ofReal (H 0 t x))
            (measurable_const.add (hm _ (hHt 0))),
          lintegral_add_left (f := fun _ => (4 : ℝ≥0∞)) measurable_const, lintegral_const,
          measure_univ, mul_one,
          hlo _ (hHt 0) (fun x => normSq0S_nonneg _ _ _ _),
          hlo _ (hHt 1) (fun x => normSq0S_nonneg _ _ _ _),
          hlo _ hgfc (fun x => normGradSqFun_nonneg _ _ _)]
      _ ≤ ENNReal.ofReal 4 + ENNReal.ofReal 2 + ENNReal.ofReal 2 + ENNReal.ofReal (5 / 2) := by
        rw [ENNReal.ofReal_ofNat]
        gcongr
        · exact (htH 0).le
        · exact (htH 1).le
      _ ≤ ((11 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        rw [show ((11 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 11 by simp]
        exact ENNReal.ofReal_le_ofReal (by norm_num)

end Row

/-- Good derivative-load times on late rows. -/
theorem closedRowDerivativeLoadGoodTimes : ClosedRowDerivativeLoadGoodTimesStatement.{u, uE} := by
  intro E _ _ _ hdim A X δ y htime hδ hδ0 hstart hreg _ hy _
  refine ⟨11, ?_⟩
  have hev : ∀ᶠ i in atTop, δ i ≤ 1 / 16 :=
    hδ0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [hev] with i hi
  exact closedRow_load_good_times hdim (X i) (htime i) (hδ i) hi (hstart i) (hreg i) (hy i)

end RicciFlow.Bamler.Structure
