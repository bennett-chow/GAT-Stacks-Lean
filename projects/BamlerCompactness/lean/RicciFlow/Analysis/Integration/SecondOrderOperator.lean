/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SecondOrderOperatorBounds
import RicciFlow.Analysis.Integration.CompactSpatialDerivatives

/-!
# Commuting actual second-order operators with compact integration

Only two spatial derivatives and their joint continuity are required. The compact
sample space has no differentiable structure, and the operator coefficients need
no regularity for this pointwise identity. Genuine integrability is a conclusion.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): private `partialDeriv_two_of_contDiffAt` from
`partialDeriv_partialDeriv_eq_iteratedFDeriv_two` in
`Analysis/Calculus/PartialDerivative/Iterated.lean`. Changes: smoothness of class `C²` in place of
`C^∞`; the proof is condensed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
namespace DifferentialGeometry.Integral.Measure
variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem partialDeriv_two_of_contDiffAt
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (i j : Fin (Module.finrank ℝ E)) :
    partialDeriv i (partialDeriv j u) x =
      iteratedFDeriv ℝ 2 u x ![chartModelBasis E i, chartModelBasis E j] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun z => fderiv ℝ u z (chartModelBasis E j)) x
    (chartModelBasis E i) = _
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]

/-- A genuine scalar second-order coordinate operator commutes with a fixed finite
measure on a compact sample space. Input C2 regularity and continuity of its actual
jets through order two suffice; no differentiability in the sample is assumed. -/
theorem coordinateSecondOrderOperator_integral
    (μ : Measure X) [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U)
    (a : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ)
    (b : Fin (Module.finrank ℝ E) → E → ℝ) (c : E → ℝ)
    (f : E → X → ℝ)
    (hf : ∀ y, ContDiffOn ℝ 2 (fun x => f x y) U)
    (hjets : ∀ q ≤ 2, ContinuousOn
      (fun p : E × X => iteratedFDeriv ℝ q (fun x => f x p.2) p.1) (U ×ˢ univ))
    {x : E} (hx : x ∈ U) :
    Integrable (fun y => coordinateSecondOrderOperator a b c (fun z => f z y) x) μ ∧
      coordinateSecondOrderOperator a b c (fun z => ∫ y, f z y ∂μ) x =
        ∫ y, coordinateSecondOrderOperator a b c (fun z => f z y) x ∂μ := by
  classical
  have hI := contDiffOn_integral_of_continuous_iteratedFDeriv (μ := μ) hU hf hjets
  have hc (q : ℕ) (hq : q ≤ 2) :
      Continuous (fun y => iteratedFDeriv ℝ q (fun z => f z y) x) :=
    (hjets q hq).comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hx, mem_univ y⟩)
  have hi (q : ℕ) (hq : q ≤ 2) :
      Integrable (fun y => iteratedFDeriv ℝ q (fun z => f z y) x) μ :=
    integrableOn_univ.mp ((hc q hq).continuousOn.integrableOn_compact isCompact_univ)
  have hiv (q : ℕ) (hq : q ≤ 2) (v : Fin q → E) :
      Integrable (fun y => iteratedFDeriv ℝ q (fun z => f z y) x v) μ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => E) ℝ v).integrable_comp (hi q hq)
  have hi0 : Integrable (f x) μ := by
    simpa only [iteratedFDeriv_zero_apply] using hiv 0 (by omega) (fun i => Fin.elim0 i)
  have hi1 (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun y => partialDeriv i (fun z => f z y) x) μ := by
    simpa only [← partialDeriv_eq_iteratedFDeriv_one] using
      hiv 1 (by omega) ![chartModelBasis E i]
  have hi2 (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun y => partialDeriv i (partialDeriv j (fun z => f z y)) x) μ := by
    apply (hiv 2 (by omega) ![chartModelBasis E i, chartModelBasis E j]).congr
    exact Eventually.of_forall fun y =>
      (partialDeriv_two_of_contDiffAt ((hf y).contDiffAt (hU.mem_nhds hx)) i j).symm
  have he1 (i : Fin (Module.finrank ℝ E)) :
      partialDeriv i (fun z => ∫ y, f z y ∂μ) x =
        ∫ y, partialDeriv i (fun z => f z y) x ∂μ := by
    rw [partialDeriv_eq_iteratedFDeriv_one,
      iteratedFDeriv_integral_of_continuous_iteratedFDeriv (μ := μ) (n := 2)
        (k := 1) hU hf hjets (by decide) hx,
      ContinuousMultilinearMap.integral_apply (hi 1 (by omega))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => (partialDeriv_eq_iteratedFDeriv_one _ i x).symm
  have he2 (i j : Fin (Module.finrank ℝ E)) :
      partialDeriv i (partialDeriv j (fun z => ∫ y, f z y ∂μ)) x =
        ∫ y, partialDeriv i (partialDeriv j (fun z => f z y)) x ∂μ := by
    rw [partialDeriv_two_of_contDiffAt (hI.contDiffAt (hU.mem_nhds hx)),
      iteratedFDeriv_integral_of_continuous_iteratedFDeriv (μ := μ) (n := 2)
        (k := 2) hU hf hjets (by decide) hx,
      ContinuousMultilinearMap.integral_apply (hi 2 (by omega))]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      (partialDeriv_two_of_contDiffAt ((hf y).contDiffAt (hU.mem_nhds hx)) i j).symm)
  have hiS := integrable_finsetSum (μ := μ) Finset.univ (fun i _ =>
    integrable_finsetSum (μ := μ) Finset.univ (fun j _ => (hi2 i j).const_mul (a i j x)))
  have hiF := integrable_finsetSum (μ := μ) Finset.univ
    (fun i _ => (hi1 i).const_mul (b i x))
  refine ⟨(hiS.add hiF).add (hi0.const_mul (c x)), ?_⟩
  simp only [coordinateSecondOrderOperator, he1, he2]
  have hsum := integral_add (hiS.add hiF) (hi0.const_mul (c x))
  simp only [Pi.add_apply] at hsum
  rw [hsum, integral_add hiS hiF,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (hi2 i j).const_mul _)),
    integral_finsetSum _ (fun i _ => (hi1 i).const_mul _)]
  simp only [integral_finsetSum _ (fun j _ => (hi2 _ j).const_mul _), integral_const_mul]

end DifferentialGeometry.Integral.Measure
