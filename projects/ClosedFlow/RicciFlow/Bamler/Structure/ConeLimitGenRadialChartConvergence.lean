/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadialTransfer
import RicciFlow.Bamler.Structure.ConeLimitRadialChartConvergence

/-! # Chart convergence of the radial window slice integrals, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). The dimension-`n` mirror of
`ConeLimitRadialChartConvergence`: `RadialWindowChartConvergenceStatementGen` is closed over

* `RadialChartDensityStatementGen` (the pulled back row measures in a chart are the limit
  volume with densities converging uniformly to `(4π(τ∞ - σ))^{-n/2} e^{-f∞(σ)}`), and
* `RadialChartIntegrandStatementGen` (the row integrands read through the charts converge
  uniformly to the limit defects).

The perturbation estimates `setLIntegral_ofReal_mul_le_add` and
`exists_pos_measure_mul_ofReal_le` of the four-dimensional file are reused.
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
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Child (measure in the chart), dimension `n`.** On the compact chart set `c⁻¹(K')`, the
pulled back row conjugate measures at the times `t i + σ` are eventually, for all
`σ ∈ [σ₀, σ₁]`, the limit Riemannian volume with measurable nonnegative densities `ρ i σ`,
which converge to the limit Gaussian density uniformly on `[σ₀, σ₁] × c⁻¹(K')`. -/
def RadialChartDensityStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (R : RadialWindowGen L c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' →
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∃ ρ : ℕ → ℝ → L.Limit → ℝ,
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, ∀ x ∈ c.symm '' K',
      |ρ i σ x - R.density σ x| ≤ η) ∧
    ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁, Measurable (ρ i σ) ∧ (∀ x, 0 ≤ ρ i σ x) ∧
      (L.pullbackMeasure (R.subsequence i) (t (L.subsequence (R.subsequence i)) + σ)).restrict
          (c.symm '' K') =
        ((riemannianVolumeMeasure (𝓡 n) L.Limit L.metric).restrict (c.symm '' K')).withDensity
          fun x => ENNReal.ofReal (ρ i σ x)

/-- **Child (integrands in the chart).** The row Hessian, energy and pairing integrands at
the times `t i + σ`, read through the charts, converge to the limit defects uniformly on
`[σ₀, σ₁] × c⁻¹(K')`. -/
def RadialChartIntegrandStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (R : RadialWindowGen L c K),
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
theorem radialWindowChartConvergenceGen_of_children {n k : ℕ}
    (hdens : RadialChartDensityStatementGen.{u} E n k)
    (hintg : RadialChartIntegrandStatementGen.{u} E n k) :
    RadialWindowChartConvergenceStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c ε hε
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have _ : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 n) L.Limit L.metric) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts L.metric
  have hw := R.width_le
  have hKt : K' ⊆ c.target := hK'.trans R.nbhd_subset
  have hScpt : IsCompact (c.symm '' K') := hK'c.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  have hSm : MeasurableSet (c.symm '' K') := hScpt.isClosed.measurableSet
  have hV : riemannianVolumeMeasure (𝓡 n) L.Limit L.metric (c.symm '' K') ≠ ⊤ :=
    hScpt.measure_lt_top.ne
  have hbox : IsCompact (Icc σ₀ σ₁ ×ˢ K') := isCompact_Icc.prod hK'c
  have hboxsub : Icc σ₀ σ₁ ×ˢ K' ⊆ Ioo (-R.width) R.width ×ˢ R.nbhd :=
    prod_mono (Icc_subset_Ioo h0 h1) hK'
  have hbound (D : ℝ → L.Limit → ℝ)
      (hD : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => D p.1 (c.symm p.2))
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
  have hdc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => R.density p.1 (c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) := by
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp_continuousOn
      R.potential_smooth.continuousOn.neg)
    refine (continuousOn_heatNormalizationGen n).comp (by fun_prop) fun p hp => ?_
    have : p.1 < R.width := hp.1.2
    exact mem_Ioi.mpr (by linarith)
  obtain ⟨ρ, hρc, hρm⟩ :=
    hdens hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  obtain ⟨hcH, hcE, hcP⟩ := radialWindowDefectContinuityGen X y t L c hc K R
  obtain ⟨Bd, hBd0, hBd⟩ := hbound R.density hdc
  obtain ⟨BH, hBH0, hBH⟩ := hbound _ hcH
  obtain ⟨BE, hBE0, hBE⟩ := hbound _ hcE
  choose BP hBP0 hBP using fun a => hbound _ (hcP a)
  have hBPs : 0 ≤ ∑ a, BP a := Finset.sum_nonneg fun a _ => hBP0 a
  obtain ⟨η, hη, hηε⟩ := exists_pos_measure_mul_ofReal_le hV
    (B := BH + BE + ∑ a, BP a + Bd) (by positivity) hε
  filter_upwards [hρc η hη, hρm, hintg hdim hk A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1
    K' hK' hK'c η hη] with i hρi hmi hci σ hσ
  obtain ⟨hmeas, hρ0, hmeq⟩ := hmi σ hσ
  have hrow (G : ℝ → (X (L.subsequence (R.subsequence i))).data.M → ℝ) :
      R.rowSliceIntegral (R.subsequence i) G σ K' =
        ∫⁻ x in c.symm '' K', ENNReal.ofReal (ρ i σ x *
          G (t (L.subsequence (R.subsequence i)) + σ) (L.chart (R.subsequence i) x))
          ∂riemannianVolumeMeasure (𝓡 n) L.Limit L.metric := by
    simp only [RadialWindowGen.rowSliceIntegral]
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

end RicciFlow.Bamler.Structure
