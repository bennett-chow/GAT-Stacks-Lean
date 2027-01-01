/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice
import RicciFlow.Bamler.Structure.ExponentialPotential
import Mathlib.Probability.Moments.Basic

/-! # The row tail under the working assumption

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. The frozen statement
`RowSliceTailWAStatement` bounds the conjugate mass of the slice points with
small curvature radius or large potential. It splits into two tails.

* **Large potential** (proved here). Almost staticity at scale one gives
  `R ≥ -δ ≥ -1` on the slice, so `Prop_int_ealphaf`
  (`integral_exp_kernelPotential_le`) gives `∫ e^{f/2} dν ≤ e^{(4 + τ)/2} ≤ e^3`,
  and Chebyshev gives `ν {f > G} ≤ e^{3 - G/2}`, uniformly along the rows.
* **Small curvature radius** (the child `RowSliceRadiusTailWAStatement`). Under
  `Aspt_working_ass` (line 4581) with `Δ ≥ 3`, `Prop_Quantitative_Strat_preliminary`
  (line 3405) and the covering argument of `Prop_cover_sublevel_tdrrm` (line 4931)
  cover `{r_Rm < ρ}` inside a `P*`-neighbourhood by `C ρ^{-n-2+Δ-ε'}` parabolic
  balls of radius `ρ`, each of conjugate mass `≤ C ρ^n` at the slice
  (`Lem_nu_Pstar_bound`), so the mass is `≤ C ρ^{Δ-2-ε'} → 0`; outside the
  neighbourhood the mass is small by Gaussian concentration. This is the
  finite-flow form of `Thm_SS_dimension_bound_limit`(b), and it does not use
  Prop 17.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The potential tail -/

/-- Along split static rows, the conjugate mass of the slice points with potential
above `G` is at most `e^{3 - G/2}`. -/
theorem SplitStaticRows.slice_potential_tail_le {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (hdim : Module.finrank ℝ E = 4)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) (G : ℝ) :
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
          (X i).data.basepoint x} ≤ ENNReal.ofReal (Real.exp (3 - G / 2)) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have h4 : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  have ha := hage i
  have hJ := hrows.regular i
  have hK := (X i).isKernel
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have has : (X i).kernelStart ≤ t i := by linarith [ha.2]
  have hsT : t i < (X i).time := by linarith [ha.1]
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hJ
  have hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt ((X i).data.S.base.metric (t i)) x := by
    intro x
    have hband : t i ∈ Icc (splittingStart (X i).time (δ i) 1)
        (splittingEnd (X i).time (δ i) 1) := by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      constructor <;> linarith [ha.1, ha.2]
    have hh := (hrows.static i).scalar_lower (t i) hband x
    simp only [inv_one, one_pow, mul_one] at hh
    linarith
  let ν := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint (t i)
  let f := kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
    (X i).data.basepoint
  have : IsProbabilityMeasure ν :=
    hK.isProbabilityMeasure_conjugate has hsT.le le_rfl (X i).data.basepoint
  have hc : Continuous f :=
    (kernelPotential_contMDiff hK has hsT le_rfl (X i).data.basepoint).continuous
  have hi : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * f x)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := ProbabilityTheory.measure_ge_le_exp_mul_mgf G (by norm_num : (0 : ℝ) ≤ 1 / 2) hi
  have he := integral_exp_kernelPotential_le (X i).data.S (X i).data.isSolution hflow hg hK
    has hsT le_rfl (X i).data.basepoint (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2)) hR
  change _ ≤ Real.exp (-(1 / 2 : ℝ) * G) * (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) at hb
  rw [hdim] at he
  have hreal : ν.real {x | G ≤ f x} ≤ Real.exp (3 - G / 2) := by
    refine (hb.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith [ha.2]
  calc ν {x | G < f x} ≤ ν {x | G ≤ f x} :=
      measure_mono fun _ hx => by rw [mem_ofPred_eq] at hx ⊢; exact hx.le
    _ = ENNReal.ofReal (ν.real {x | G ≤ f x}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (3 - G / 2)) := ENNReal.ofReal_le_ofReal hreal

/-! ## The curvature-radius child -/

/-- **Child (curvature-radius tail under the working assumption).** In dimension four,
under `WorkingAssumptionStatement E Δ` with `3 ≤ Δ`, for every entropy budget `A` and
every `ε > 0` there is `ρ > 0` such that every closed unit source with a regular kernel
slab of length at least four and Nash entropy at least `-A` gives conjugate mass at most
`ε` to the points of any slice of age in `[1, 2]` with curvature radius below `ρ`.
Source: Bamler III, `Prop_Quantitative_Strat_preliminary`, `Prop_cover_sublevel_tdrrm`
and `Lem_nu_Pstar_bound` (finite-flow form of `Thm_SS_dimension_bound_limit`(b)). -/
def RowSliceRadiusTailWAStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Δ : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E Δ → 3 ≤ Δ →
  ∀ (A ε : ℝ), 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ),
    X.kernelStart ≤ X.time - 4 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.time - s ∈ Icc (1 : ℝ) 2 →
    conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
      {x | curvatureRadius X.data.S x s < ENNReal.ofReal ρ} ≤ ENNReal.ofReal ε

/-- Split static rows have kernel slabs of length at least four. -/
theorem SplitStaticRows.kernelStart_le_sub_four {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    (X i).kernelStart ≤ (X i).time - 4 := by
  have hδ := hrows.tolerance_pos i
  have h4 : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith [hrows.tolerance_le i]
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  linarith

/-! ## Assembly -/

/-- **The row tail under the working assumption, closed over the curvature-radius
child.** The potential tail is proved (`SplitStaticRows.slice_potential_tail_le`). -/
theorem rowSliceTailWA_of_children {k Δ : ℕ}
    (hrad : RowSliceRadiusTailWAStatement.{u} E Δ) :
    RowSliceTailWAStatement.{u} E k Δ := by
  intro hdim hWA hΔ A X δ y hrows _ t hage ε hε
  obtain ⟨ρ, hρ, hR⟩ := hrad hdim hWA hΔ A (ε / 2) (half_pos hε)
  refine ⟨ρ, hρ, 2 * (3 - Real.log (ε / 2)), Eventually.of_forall fun i => ?_⟩
  have hP := hrows.slice_potential_tail_le hdim hage i (2 * (3 - Real.log (ε / 2)))
  have hexp : Real.exp (3 - 2 * (3 - Real.log (ε / 2)) / 2) = ε / 2 := by
    rw [show 3 - 2 * (3 - Real.log (ε / 2)) / 2 = Real.log (ε / 2) by ring,
      Real.exp_log (half_pos hε)]
  rw [hexp] at hP
  have hQ := hR (X i) (t i) (hrows.kernelStart_le_sub_four i) (hrows.regular i)
    (hrows.entropy i) (hage i)
  rw [ofPred_or]
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hQ hP
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end RicciFlow.Bamler.Structure
