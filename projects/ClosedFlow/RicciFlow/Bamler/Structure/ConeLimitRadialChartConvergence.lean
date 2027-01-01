/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialDefects

/-! # Chart convergence of the radial window slice integrals

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). The child
`RadialWindowChartConvergenceStatement` of `ConeLimitRadialDefects.lean` is closed here
over two named children:

* `RadialChartDensityStatement` (measure in the chart): on the compact chart set
  `c⁻¹(K')`, the pulled back row conjugate measure at time `t i + σ` is eventually the limit
  Riemannian volume with a measurable nonnegative density `ρ i σ`, and `ρ i σ` converges to
  the limit Gaussian density `(4π(τ∞ - σ))⁻² e^{-f∞(σ)}` uniformly on
  `[σ₀, σ₁] × c⁻¹(K')`. This is the change of variables for the slice volume under the
  chart (an injective immersion between four-manifolds on its domain, eventually), the
  formula `K = (4πτ)⁻² e^{-f}` for the positive kernel, and the uniform convergence of the
  potentials, ages and pulled back metric coefficients on the window.
* `RadialChartIntegrandStatement` (integrands in the chart): the row Hessian, energy and
  pairing integrands at `t i + σ`, read at `chart x`, converge to the limit defects at
  `(σ, x)` uniformly on `[σ₀, σ₁] × c⁻¹(K')`. In chart coordinates they are continuous
  functions of the 2-jets of the potentials and coordinates and of the 1-jets of the metric
  coefficients, all of which converge uniformly there, with the entropies and ages.

The rest is proved here: a uniform perturbation estimate for the set integrals
(`setLIntegral_ofReal_mul_le_add`), using the boundedness of the limit density and of the
limit defects on the compact box (`radialWindowDefectContinuity`) and the finiteness of the
limit volume of `c⁻¹(K')`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## A uniform perturbation estimate -/

/-- If `ρ` is uniformly `η`-close to `d` and `F` to `D` on `S`, with `|d| ≤ Bd` and
`|D| ≤ BD` there, then the set integral of `d D` is at most that of `ρ F` plus
`μ(S) η (BD + Bd + η)`. -/
theorem setLIntegral_ofReal_mul_le_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : Set α} (hS : MeasurableSet S) {d D ρ F : α → ℝ} {Bd BD η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ x ∈ S, |d x| ≤ Bd) (hD : ∀ x ∈ S, |D x| ≤ BD)
    (hρ : ∀ x ∈ S, |ρ x - d x| ≤ η) (hF : ∀ x ∈ S, |F x - D x| ≤ η) :
    ∫⁻ x in S, ENNReal.ofReal (d x * D x) ∂μ ≤
      ∫⁻ x in S, ENNReal.ofReal (ρ x * F x) ∂μ + μ S * ENNReal.ofReal (η * (BD + Bd + η)) := by
  calc ∫⁻ x in S, ENNReal.ofReal (d x * D x) ∂μ
      ≤ ∫⁻ x in S, (ENNReal.ofReal (ρ x * F x) + ENNReal.ofReal (η * (BD + Bd + η))) ∂μ := by
        refine setLIntegral_mono' hS fun x hx => ?_
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        have h1 := hd x hx
        have h2 := hD x hx
        have h3 := hρ x hx
        have h4 := hF x hx
        have e : d x * D x - ρ x * F x = (d x - ρ x) * D x + ρ x * (D x - F x) := by ring
        have hρb : |ρ x| ≤ Bd + η := by
          calc |ρ x| = |(ρ x - d x) + d x| := by ring_nf
            _ ≤ |ρ x - d x| + |d x| := abs_add_le _ _
            _ ≤ Bd + η := by linarith
        have t1 : (d x - ρ x) * D x ≤ η * BD := by
          calc (d x - ρ x) * D x ≤ |(d x - ρ x) * D x| := le_abs_self _
            _ = |ρ x - d x| * |D x| := by rw [abs_mul, abs_sub_comm]
            _ ≤ η * BD := mul_le_mul h3 h2 (abs_nonneg _) hη
        have t2 : ρ x * (D x - F x) ≤ (Bd + η) * η := by
          calc ρ x * (D x - F x) ≤ |ρ x * (D x - F x)| := le_abs_self _
            _ = |ρ x| * |F x - D x| := by rw [abs_mul, abs_sub_comm (D x)]
            _ ≤ (Bd + η) * η := mul_le_mul hρb h4 (abs_nonneg _) ((abs_nonneg _).trans hρb)
        nlinarith
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]

/-- For a set of finite measure the perturbation error can be made smaller than any
`ε > 0`. -/
theorem exists_pos_measure_mul_ofReal_le {V : ℝ≥0∞} (hV : V ≠ ⊤) {B ε : ℝ} (hB : 0 ≤ B)
    (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ V * ENNReal.ofReal (η * (B + η)) ≤ ENNReal.ofReal ε := by
  set v := V.toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hden : 0 < (v + 1) * (B + 1) := by positivity
  refine ⟨min 1 (ε / ((v + 1) * (B + 1))), lt_min one_pos (div_pos hε hden), ?_⟩
  set η := min 1 (ε / ((v + 1) * (B + 1)))
  have hη0 : 0 ≤ η := le_min zero_le_one (div_pos hε hden).le
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / ((v + 1) * (B + 1)) := min_le_right _ _
  have hprod : η * (B + η) ≤ ε / (v + 1) := by
    calc η * (B + η) ≤ η * (B + 1) := by gcongr
      _ ≤ ε / ((v + 1) * (B + 1)) * (B + 1) := by gcongr
      _ = ε / (v + 1) := by field_simp
  rw [← ENNReal.ofReal_toReal (a := V) hV, ← ENNReal.ofReal_mul hv]
  refine ENNReal.ofReal_le_ofReal ?_
  calc v * (η * (B + η)) ≤ v * (ε / (v + 1)) := by gcongr
    _ ≤ (v + 1) * (ε / (v + 1)) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

section Chart
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Child (measure in the chart).** On the compact chart set `c⁻¹(K')`, the pulled back
row conjugate measures at the times `t i + σ` are eventually, for all `σ ∈ [σ₀, σ₁]`, the
limit Riemannian volume with measurable nonnegative densities `ρ i σ`, which converge to
the limit Gaussian density uniformly on `[σ₀, σ₁] × c⁻¹(K')`. -/
def RadialChartDensityStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin 4))) (R : RadialWindow L c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' →
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∃ ρ : ℕ → ℝ → L.Limit → ℝ,
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K',
      |ρ i σ x - R.density σ x| ≤ η) ∧
    ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, Measurable (ρ i σ) ∧ (∀ x, 0 ≤ ρ i σ x) ∧
      (L.pullbackMeasure (R.subsequence i) (t (L.subsequence (R.subsequence i)) + σ)).restrict
          (c.symm '' K') =
        ((riemannianVolumeMeasure (𝓡 4) L.Limit L.metric).restrict (c.symm '' K')).withDensity
          fun x => ENNReal.ofReal (ρ i σ x)

/-- **Child (integrands in the chart).** The row Hessian, energy and pairing integrands at
the times `t i + σ`, read through the charts, converge to the limit defects uniformly on
`[σ₀, σ₁] × c⁻¹(K')`. -/
def RadialChartIntegrandStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin 4))) (R : RadialWindow L c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' → ∀ η : ℝ, 0 < η →
  ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K',
    |(X (L.subsequence (R.subsequence i))).radialHessianIntegrand
        (y (L.subsequence (R.subsequence i))) (t (L.subsequence (R.subsequence i)) + σ)
        (L.chart (R.subsequence i) x) - R.hessianDefect σ x| ≤ η ∧
      |(X (L.subsequence (R.subsequence i))).radialEnergyIntegrand
        (y (L.subsequence (R.subsequence i))) (t (L.subsequence (R.subsequence i)) + σ)
        (L.chart (R.subsequence i) x) - R.energyDefect σ x| ≤ η ∧
      ∀ a : Fin k, |(X (L.subsequence (R.subsequence i))).radialPairingIntegrand
        (y (L.subsequence (R.subsequence i))) a (t (L.subsequence (R.subsequence i)) + σ)
        (L.chart (R.subsequence i) x) - R.pairingDefect a σ x| ≤ η

/-- **Chart convergence**, closed over the density and integrand children. -/
theorem radialWindowChartConvergence_of_children {k : ℕ}
    (hdens : RadialChartDensityStatement.{u} E k)
    (hintg : RadialChartIntegrandStatement.{u} E k) :
    RadialWindowChartConvergenceStatement.{u} E k := by
  intro hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c ε hε
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have _ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 4) L.Limit L.metric) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts L.metric
  have hw := R.width_le
  have hKt : K' ⊆ c.target := hK'.trans R.nbhd_subset
  have hScpt : IsCompact (c.symm '' K') := hK'c.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hSm : MeasurableSet (c.symm '' K') := hScpt.isClosed.measurableSet
  have hV : riemannianVolumeMeasure (𝓡 4) L.Limit L.metric (c.symm '' K') ≠ ⊤ :=
    hScpt.measure_lt_top.ne
  have hbox : IsCompact (Icc σ₀ σ₁ ×ˢ K') := isCompact_Icc.prod hK'c
  have hboxsub : Icc σ₀ σ₁ ×ˢ K' ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd :=
    prod_mono (Icc_subset_Ioo h0 h1) hK'
  have hbound (D : ℝ → L.Limit → ℝ)
      (hD : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => D p.1 (c.symm p.2))
        (Ioo (-R.width) R.width ×ˢ R.nbhd)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K', |D σ x| ≤ B := by
    obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn (hD.mono hboxsub)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    rintro σ hσ _ ⟨z, hz, rfl⟩
    have := hB (σ, z) ⟨hσ, hz⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hage1 : 1 ≤ L.age :=
    ge_of_tendsto L.age_converges (Eventually.of_forall fun i => (hage _).1)
  have hdc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => R.density p.1 (c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) := by
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn
      R.potential_smooth.continuousOn.neg)
    refine ((ContinuousOn.inv₀ (by fun_prop) fun p hp => ?_)).pow 2
    have : p.1 < R.width := hp.1.2
    have : 0 < L.age - p.1 := by linarith
    positivity
  obtain ⟨ρ, hρc, hρm⟩ := hdens hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  obtain ⟨hcH, hcE, hcP⟩ := radialWindowDefectContinuity X y t L c hc K R
  obtain ⟨Bd, hBd0, hBd⟩ := hbound R.density hdc
  obtain ⟨BH, hBH0, hBH⟩ := hbound _ hcH
  obtain ⟨BE, hBE0, hBE⟩ := hbound _ hcE
  choose BP hBP0 hBP using fun a => hbound _ (hcP a)
  have hBPs : 0 ≤ ∑ a, BP a := Finset.sum_nonneg fun a _ => hBP0 a
  obtain ⟨η, hη, hηε⟩ := exists_pos_measure_mul_ofReal_le hV
    (B := BH + BE + ∑ a, BP a + Bd) (by positivity) hε
  filter_upwards [hρc η hη, hρm, hintg hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1
    K' hK' hK'c η hη] with i hρi hmi hci σ hσ
  obtain ⟨hmeas, hρ0, hmeq⟩ := hmi σ hσ
  have hrow (G : ℝ → (X (L.subsequence (R.subsequence i))).data.M → ℝ) :
      R.rowSliceIntegral (R.subsequence i) G σ K' =
        ∫⁻ x in c.symm '' K', ENNReal.ofReal (ρ i σ x *
          G (t (L.subsequence (R.subsequence i)) + σ) (L.chart (R.subsequence i) x))
          ∂riemannianVolumeMeasure (𝓡 4) L.Limit L.metric := by
    simp only [RadialWindow.rowSliceIntegral]
    rw [hmeq, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply, ENNReal.ofReal_mul (hρ0 x)]
  have key (D : ℝ → L.Limit → ℝ) (BD : ℝ) (hBD : BD + Bd ≤ BH + BE + ∑ a, BP a + Bd)
      (hDb : ∀ x ∈ c.symm '' K', |D σ x| ≤ BD)
      (G : ℝ → (X (L.subsequence (R.subsequence i))).data.M → ℝ)
      (hG : ∀ x ∈ c.symm '' K', |G (t (L.subsequence (R.subsequence i)) + σ)
        (L.chart (R.subsequence i) x) - D σ x| ≤ η) :
      R.sliceIntegral D σ K' ≤ R.rowSliceIntegral (R.subsequence i) G σ K' +
        ENNReal.ofReal ε := by
    rw [hrow]
    refine (setLIntegral_ofReal_mul_le_add _ hSm hη.le (hBd σ hσ) hDb (hρi σ hσ) hG).trans ?_
    refine add_le_add le_rfl (le_trans ?_ hηε)
    gcongr
  refine ⟨key _ BH (by linarith) (hBH σ hσ) _ fun x hx => (hci σ hσ x hx).1,
    key _ BE (by linarith) (hBE σ hσ) _ fun x hx => (hci σ hσ x hx).2.1,
    fun a => key _ (BP a) ?_ (hBP a σ hσ) _ fun x hx => (hci σ hσ x hx).2.2 a⟩
  have := Finset.single_le_sum (fun b _ => hBP0 b) (Finset.mem_univ a)
  linarith

end Chart

end RicciFlow.Bamler.Structure
