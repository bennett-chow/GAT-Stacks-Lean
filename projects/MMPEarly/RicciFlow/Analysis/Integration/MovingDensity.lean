/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactIntegralJets
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Derivatives of integrals against an actual moving density

The measures are `μ.withDensity (ENNReal.ofReal ∘ w t)`. Nonnegativity of `w` is
used to identify their integrals with the actual weighted Bochner integrals.
The density and integrand are differentiated as functions of real time; no metric
or Ricci-flow evolution equation is assumed or asserted.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [CompleteSpace V] in
private theorem integral_withDensity_ofReal_eq (μ : Measure X)
    {w : X → ℝ} (hw : Continuous w) (hn : ∀ z, 0 ≤ w z) (f : X → V) :
    ∫ z, f z ∂μ.withDensity (fun z => ENNReal.ofReal (w z)) = ∫ z, w z • f z ∂μ := by
  have h := integral_withDensity_eq_integral_toReal_smul (μ := μ)
    (ENNReal.continuous_ofReal.comp hw).measurable (by simp) f
  calc
    _ = ∫ z, (ENNReal.ofReal (w z)).toReal • f z ∂μ := by
      simpa only [Function.comp_def] using h
    _ = _ := integral_congr_ae (ae_of_all μ fun z => by
      dsimp only
      rw [ENNReal.toReal_ofReal (hn z)])

/-- The derivative of integration against a nonnegative moving density contains
both the actual integrand derivative and the actual density derivative.
Compact continuity supplies all measurability, integrability and local domination. -/
theorem hasDerivAt_integral_withDensity_ofReal_compactOn
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set ℝ} (hU : IsOpen U)
    {w : ℝ → X → ℝ} {f : ℝ → X → V}
    (hw : ∀ z, ContDiffOn ℝ 1 (fun s => w s z) U)
    (hf : ∀ z, ContDiffOn ℝ 1 (fun s => f s z) U)
    (hw₀ : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (U ×ˢ univ))
    (hf₀ : ContinuousOn (fun q : ℝ × X => f q.1 q.2) (U ×ˢ univ))
    (hw₁ : ContinuousOn (fun q : ℝ × X => deriv (fun s => w s q.2) q.1) (U ×ˢ univ))
    (hf₁ : ContinuousOn (fun q : ℝ × X => deriv (fun s => f s q.2) q.1) (U ×ˢ univ))
    (hn : ∀ s ∈ U, ∀ z, 0 ≤ w s z) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s => ∫ z, f s z ∂μ.withDensity (fun z => ENNReal.ofReal (w s z)))
      (∫ z, w t z • deriv (fun s => f s z) t + deriv (fun s => w s z) t • f t z ∂μ) t := by
  let D : ℝ → X → V := fun s z =>
    w s z • deriv (fun y => f y z) s + deriv (fun y => w y z) s • f s z
  let L : V ≃L[ℝ] (ℝ →L[ℝ] V) := ContinuousLinearMap.toSpanSingletonCLE
  have hD : ContinuousOn (fun q : ℝ × X => D q.1 q.2) (U ×ˢ univ) :=
    (hw₀.smul hf₁).add (hw₁.smul hf₀)
  have hd (s : ℝ) (hs : s ∈ U) (z : X) :
      HasDerivAt (fun y => w y z • f y z) (D s z) s :=
    (((hw z).contDiffAt (hU.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt.smul
      (((hf z).contDiffAt (hU.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hFD := hasFDerivAt_integral_compactOn μ hU
    (fun s z => w s z • f s z) (fun s z => L (D s z))
    (hw₀.smul hf₀) (L.continuous.comp_continuousOn hD)
    (fun s hs z => (hd s hs z).hasFDerivAt) t ht
  have hcD := hD.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z => ⟨ht, mem_univ z⟩)
  have hiD : Integrable (D t) μ :=
    integrableOn_univ.mp (hcD.continuousOn.integrableOn_compact isCompact_univ)
  have hLI := L.toContinuousLinearMap.integral_comp_comm hiD
  have hweighted : HasDerivAt (fun s => ∫ z, w s z • f s z ∂μ) (∫ z, D t z ∂μ) t := by
    have hFD' := hFD.congr_fderiv hLI
    simpa [L] using hFD'.hasDerivAt
  apply hweighted.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact integral_withDensity_ofReal_eq μ
    (hw₀.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hs, mem_univ z⟩)) (hn s hs) (f s)

/-- The mean with respect to the actual moving measure has the density-corrected
quotient derivative. Only positive total mass at the differentiation point is
required; the mass equals the finite real integral of `w` by compact continuity. -/
theorem hasDerivAt_normalized_integral_withDensity_ofReal_compactOn
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set ℝ} (hU : IsOpen U)
    {w f : ℝ → X → ℝ}
    (hw : ∀ z, ContDiffOn ℝ 1 (fun s => w s z) U)
    (hf : ∀ z, ContDiffOn ℝ 1 (fun s => f s z) U)
    (hw₀ : ContinuousOn (fun q : ℝ × X => w q.1 q.2) (U ×ˢ univ))
    (hf₀ : ContinuousOn (fun q : ℝ × X => f q.1 q.2) (U ×ˢ univ))
    (hw₁ : ContinuousOn (fun q : ℝ × X => deriv (fun s => w s q.2) q.1) (U ×ˢ univ))
    (hf₁ : ContinuousOn (fun q : ℝ × X => deriv (fun s => f s q.2) q.1) (U ×ˢ univ))
    (hn : ∀ s ∈ U, ∀ z, 0 ≤ w s z) {t : ℝ} (ht : t ∈ U)
    (hMass : 0 < ∫ z, w t z ∂μ) :
    HasDerivAt (fun s =>
      (∫ z, f s z ∂μ.withDensity (fun z => ENNReal.ofReal (w s z))) /
        (∫ _, (1 : ℝ) ∂μ.withDensity (fun z => ENNReal.ofReal (w s z))))
      (((∫ z, w t z * deriv (fun s => f s z) t +
          deriv (fun s => w s z) t * f t z ∂μ) * (∫ z, w t z ∂μ) -
        (∫ z, w t z * f t z ∂μ) * (∫ z, deriv (fun s => w s z) t ∂μ)) /
          (∫ z, w t z ∂μ) ^ 2) t := by
  have hI := hasDerivAt_integral_withDensity_ofReal_compactOn μ hU
    hw hf hw₀ hf₀ hw₁ hf₁ hn ht
  have hM := hasDerivAt_integral_withDensity_ofReal_compactOn μ hU
    hw (fun _ => contDiffOn_const (c := (1 : ℝ))) hw₀ continuousOn_const hw₁
    (by simpa only [deriv_const] using (continuousOn_const (c := (0 : ℝ)))) hn ht
  have hM' : HasDerivAt
      (fun s => ∫ _, (1 : ℝ) ∂μ.withDensity (fun z => ENNReal.ofReal (w s z)))
      (∫ z, deriv (fun s => w s z) t ∂μ) t := by
    simpa only [deriv_const, smul_eq_mul, mul_zero, zero_add, mul_one] using hM
  have hwt : Continuous (w t) := hw₀.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z => ⟨ht, mem_univ z⟩)
  have hmass : (∫ _, (1 : ℝ) ∂μ.withDensity (fun z => ENNReal.ofReal (w t z))) =
      ∫ z, w t z ∂μ := by
    simpa only [smul_eq_mul, mul_one] using
      integral_withDensity_ofReal_eq μ hwt (hn t ht) (fun _ => (1 : ℝ))
  have hnum : (∫ z, f t z ∂μ.withDensity (fun z => ENNReal.ofReal (w t z))) =
      ∫ z, w t z * f t z ∂μ := by
    simpa only [smul_eq_mul] using integral_withDensity_ofReal_eq μ hwt (hn t ht) (f t)
  have hquot := hI.fun_div hM' (by rw [hmass]; exact ne_of_gt hMass)
  simpa only [hnum, hmass, smul_eq_mul] using hquot

end DifferentialGeometry.Integral.Measure
