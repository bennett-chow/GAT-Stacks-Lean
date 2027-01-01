/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # A fixed smooth test detecting a negative continuous density -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Integration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

section GeneralMeasure
variable [MeasurableSpace M] [BorelSpace M]

/-- A negative value of a continuous density in an open region is detected
by one smooth compact test with values in [0,1]. The positive gap and test
are chosen together, with their exact integral identity. -/
theorem exists_smooth_test_integral_eq_neg_two_mul
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {v : M → ℝ} (hv : Continuous v) {U : Set M} (hU : IsOpen U)
    {p : M} (hp : p ∈ U) (hvp : v p < 0) :
    ∃ χ : C^∞⟮I, M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : M → ℝ) ∧ tsupport (χ : M → ℝ) ⊆ U ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      Integrable (fun x => χ x * v x) μ ∧
      (∫ x, χ x * v x ∂μ) = -2 * beta := by
  have hn : U ∩ {x | v x < 0} ∈ 𝓝 p :=
    inter_mem (hU.mem_nhds hp) ((isOpen_lt hv continuous_const).mem_nhds hvp)
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp hn
  have hc : Continuous (fun x => χ x * v x) := χ.contMDiff.continuous.mul hv
  have hcs : HasCompactSupport (fun x => χ x * v x) := χ.hasCompactSupport.mul_right
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) hcs
  have hnn : ∀ x, 0 ≤ -(χ x * v x) := by
    intro x
    by_cases hx : x ∈ tsupport (χ : M → ℝ)
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos χ.nonneg (hχ hx).2.le)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, neg_zero]
  have hpos : 0 < ∫ x, -(χ x * v x) ∂μ :=
    hc.neg.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) hcs.neg hnn
      (by rw [χ.eq_one, one_mul]; exact neg_ne_zero.mpr hvp.ne)
  rw [integral_neg] at hpos
  refine ⟨⟨χ, χ.contMDiff⟩, -(∫ x, χ x * v x ∂μ) / 2, by positivity,
    χ.hasCompactSupport, fun x hx => (hχ hx).1,
    fun x => ⟨χ.nonneg, χ.le_one⟩, hi, ?_⟩
  dsimp
  ring

end GeneralMeasure

variable [SigmaCompactSpace M]

/-- The same fixed-test construction for the actual Riemannian volume. -/
theorem exists_smooth_riemannian_test_integral_eq_neg_two_mul
    (g : SmoothRiemannianMetric I M) {v : M → ℝ} (hv : Continuous v)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) (hvp : v p < 0) :
    ∃ χ : C^∞⟮I, M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : M → ℝ) ∧ tsupport (χ : M → ℝ) ⊆ U ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      Integrable (fun x => χ x * v x) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, χ x * v x ∂riemannianVolumeMeasure (I := I) (M := M) g) = -2 * beta := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  exact exists_smooth_test_integral_eq_neg_two_mul
    (riemannianVolumeMeasure (I := I) (M := M) g) hv hU hp hvp

end RicciFlow.Geometry.Integration
