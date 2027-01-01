/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.WeakRealization
import RicciFlow.Algebra.Lie.WeakTranslation

/-! # Local realization at an arbitrary source point -/

noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]

/-- The actual arbitrary-Lie-algebra realization can be normalized at every
point of the weak equation's open source, retaining target invertibility and
the exact differential pullback in the original coefficient norm. -/
theorem exists_C1_local_realization_of_weak_at
    {omega : P → P →L[ℝ] L} {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (homega : ContinuousOn omega U) (hweak : HasWeakMaurerCartanEquationOn omega U μ) :
    ∃ r > 0, ball p r ⊆ U ∧ ∃ f : P → L,
      ContDiffOn ℝ 1 f (ball p r) ∧ f p = 0 ∧
      ∀ x ∈ ball p r, (realizationForm (f x)).IsInvertible ∧
        (realizationForm (f x)).comp (fderiv ℝ f x) = omega x := by
  let V := (fun x : P => x + p) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hzero : (0 : P) ∈ V := by simpa only [V, mem_preimage, zero_add] using hp
  obtain ⟨r, hr, hrV, f, hf, hfzero, hdf⟩ := exists_C1_local_realization_of_weak hV hzero
    (homega.comp (continuous_id.add continuous_const).continuousOn (fun _ hx => hx))
    (hweak.translate p)
  have hshift (x : P) (hx : x ∈ ball p r) : x - p ∈ ball (0 : P) r := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hx
  have hrU : ball p r ⊆ U := by
    intro x hx
    have h := hrV (hshift x hx)
    simpa only [V, mem_preimage, sub_add_cancel] using h
  refine ⟨r, hr, hrU, (fun x => f (x - p)), ?_, ?_, ?_⟩
  · exact hf.comp (contDiff_id.sub contDiff_const).contDiffOn hshift
  · simpa only [sub_self] using hfzero
  · intro x hx
    refine ⟨(hdf _ (hshift x hx)).1, ?_⟩
    have hd : fderiv ℝ (fun y => f (y - p)) x = fderiv ℝ f (x - p) := by
      simpa only [ContinuousLinearMap.comp_id] using!
        ((hf.contDiffAt (isOpen_ball.mem_nhds (hshift x hx))).differentiableAt_one.hasFDerivAt.comp
          x ((hasFDerivAt_id x).sub_const p)).fderiv
    rw [hd]
    simpa only [Function.comp_def, Pi.add_apply, id_eq, sub_add_cancel] using
      (hdf _ (hshift x hx)).2

end LieAlgebra
