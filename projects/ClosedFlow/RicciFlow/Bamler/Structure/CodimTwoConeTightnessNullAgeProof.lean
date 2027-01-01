/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitSingleAge
import RicciFlow.Bamler.Structure.CodimTwoKernelTailAtAge
import RicciFlow.Bamler.Structure.CodimTwoRadialNullZeroSet
import RicciFlow.Bamler.Structure.CodimTwoRadialSliceLimit
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleProved
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.RegularPartMass
import RicciFlow.Bamler.Structure.HamiltonChartAssembly
import RicciFlow.Bamler.Structure.ChartCoresAssembly
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCompactness
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Bamler.Structure.AlmostConeSliceEquicontinuityProof

/-! # Row tightness at a null age

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
line 5894 and lines 5944–5949 (`ν^∞_t(𝒮_t) = 0` at the chosen `t = -a`, and the exhaustion
`ν^i_t(M_i \ V'_i) → 0`).

The frozen child `CodimTwoConeTightnessNullAgeStatementGen E n` of
`codimTwoConeSliceLimitGen_of_singleAge` is proved here over the regular slice at an age
(`codimTwoConeTightnessNullAge_of_regularSlice`, binder `CodimTwoRegularSliceAtAgeStatement`),
and so over the tail bad-row slice convergence (`codimTwoConeTightnessNullAge_of_slice`,
binder `CodimTwoBadRowSliceConvergenceTailStatement`, via the proved
`codimTwoRegularSliceAtAge_of_tailOnly`). The regular slice enters through the radial-null
step (`codimTwoRadialSliceLimit_of_children`), which needs the slice-measure density bound
(clause (3) of the tail statement); the hypothesis-free
`codimTwoBadRowSliceConvergenceAlong` has no such clause, so it does not fit.

The proof is the union bound of `codimTwoConeTightnessGen_of_children` at the given age:
* the small-radius mass from the proved compact capture (`regularPartCompactCapture`);
* the proved kernel tail `codimTwoKernelTailAtAgeGen` with `kernel_lt_of_potential_gt`;
* the radial null set from `codimTwoRadialNullAtAgeGen_of_sliceLimit`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **Row tightness at a null age (lines 5944–5949) over the regular slice at an age.** -/
theorem codimTwoConeTightnessNullAge_of_regularSlice {n : ℕ}
    (hSlice : CodimTwoRegularSliceAtAgeStatement.{u} E n) :
    CodimTwoConeTightnessNullAgeStatementGen.{u} E n := by
  intro _ hdim Y X y δ hlim hδ hsplit hstat hself φ R C hL a ha hnull
  have hRad : RegularPartSmallRadiusAtAgeStatement.{u} E n :=
    regularPartSmallRadiusAtAge_of_capture regularPartCompactCapture
  have hQ : CodimTwoRadialNullAtAgeGen.{u} E n :=
    codimTwoRadialNullAtAgeGen_of_sliceLimit hRad
      (codimTwoRadialSliceLimit_of_children hSlice
        (strongSplittingSliceCompactness_of_children
          (strongSplittingSliceCoordinateBound_of_children (parabolicInteriorChartBound E)
            (ricciFlowChartMetricFamilyBound E)))
        (codimTwoAlmostConeSlice_of_equicontinuity
          (almostConeSliceDefectSliceEquicontinuity _)))
  have hφ : StrictMono φ := hL.1
  obtain ⟨ψ, hψ, hq⟩ := hQ hdim Y X y δ hlim hδ hsplit hstat hself φ R C hL a ha hnull
  have hr := hRad hdim Y X hlim φ R C hL a ha hnull
  have hlimφψ : Tendsto (fun k => (X (φ (ψ k))).tolerance) atTop (𝓝 0) :=
    hlim.comp (hφ.comp hψ).tendsto_atTop
  refine ⟨ψ, hψ, ?_⟩
  intro η hη
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨ρq, hρq, hqk⟩ := hq (η / 3) hη3
  obtain ⟨r₀, hr₀, hrk⟩ := hr (η / 3) hη3
  obtain ⟨δ₀, hδ₀, htk⟩ := codimTwoKernelTailAtAgeGen.{u} (E := E) n hdim Y
    (fun k => X (φ (ψ k))) hlimφψ a ha (η / 3) hη3
  set c : ℝ := -Real.log δ₀ - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * a)
  set ρ : ℝ := min (min ρq r₀) (|c| + 1)⁻¹ with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρq hr₀) (by positivity)
  have hcρ : c ≤ ρ⁻¹ := by
    have h1 : ρ ≤ (|c| + 1)⁻¹ := min_le_right _ _
    have h2 : |c| + 1 ≤ ρ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hρ]
      exact h1
    linarith [le_abs_self c]
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hqk, hψ.tendsto_atTop.eventually hrk, htk] with k hqk' hrk' htk'
  set Z := X (φ (ψ k)) with hZ
  have hsub : (Z.coneGoodSet (y (φ (ψ k))) (Z.T - a) ρ)ᶜ ⊆
      ({x | curvatureRadius Z.S x (Z.T - a) < ENNReal.ofReal r₀} ∪
        {x | Z.K Z.p Z.T x (Z.T - a) < δ₀}) ∪
        {x | Z.radial (y (φ (ψ k))) (Z.T - a) x < ρq} := by
    intro x hx
    simp only [CodimTwoBadRowGen.coneGoodSet, mem_compl_iff, mem_ofPred_eq, not_and_or,
      not_le] at hx
    rcases hx with h | h | h
    · refine Or.inl (Or.inl ?_)
      exact h.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _)))
    · refine Or.inl (Or.inr ?_)
      refine Z.kernel_lt_of_potential_gt hδ₀ ?_ (hcρ.trans_lt h)
      have : Z.T - (Z.T - a) = a := by ring
      rw [this]
    · exact Or.inr (h.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  calc Z.sliceMeasure (Z.T - a) (Z.coneGoodSet (y (φ (ψ k))) (Z.T - a) ρ)ᶜ
      ≤ Z.sliceMeasure (Z.T - a)
          (({x | curvatureRadius Z.S x (Z.T - a) < ENNReal.ofReal r₀} ∪
            {x | Z.K Z.p Z.T x (Z.T - a) < δ₀}) ∪
            {x | Z.radial (y (φ (ψ k))) (Z.T - a) x < ρq}) := measure_mono hsub
    _ ≤ Z.sliceMeasure (Z.T - a) {x | curvatureRadius Z.S x (Z.T - a) < ENNReal.ofReal r₀} +
          Z.sliceMeasure (Z.T - a) {x | Z.K Z.p Z.T x (Z.T - a) < δ₀} +
          Z.sliceMeasure (Z.T - a) {x | Z.radial (y (φ (ψ k))) (Z.T - a) x < ρq} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add hrk' htk') hqk'
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη3.le hη3.le, ← ENNReal.ofReal_add (by positivity) hη3.le]
        congr 1
        ring

/-- **Row tightness at a null age over the tail bad-row slice convergence**
(`hSlice`, the frozen `CodimTwoBadRowSliceConvergenceTailStatement`). -/
theorem codimTwoConeTightnessNullAge_of_slice {n : ℕ}
    (hSlice : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n) :
    CodimTwoConeTightnessNullAgeStatementGen.{u} E n :=
  codimTwoConeTightnessNullAge_of_regularSlice (codimTwoRegularSliceAtAge_of_tailOnly hSlice)

end RicciFlow.Bamler.Structure
