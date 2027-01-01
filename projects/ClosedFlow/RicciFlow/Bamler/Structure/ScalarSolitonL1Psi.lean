/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonContinuity
import RicciFlow.Bamler.Structure.IntervalScalarSolitonL1AllDimensions
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # A continuous extended-real scalar soliton modulus

Bamler III arXiv2009.03243v2, `Lem_integral_soliton_id` (source2394–2401)
and the Psi convention (source1406–1409). The original finite error and its
threshold are unchanged. Dividing by `ofReal (1 - 4 * delta)` gives a positive
continuous extended-real majorant, including its transition to infinity.
Smallness is uniform on compact entropy-budget sets and all dimensions are
allowed. The geometric estimate retains the original full interval and kernel.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Bamler.Structure

/-- A positive extended-real modulus, continuous through its transition to infinity. -/
def scalarSolitonL1Psi (n : ℕ) (Y δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (scalarSolitonL1Error n Y δ) / ENNReal.ofReal (1 - 4 * δ)

private theorem error_pos (n : ℕ) (Y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < scalarSolitonL1Error n Y δ := by
  unfold scalarSolitonL1Error
  positivity

/-- The modulus is strictly positive for every positive smallness parameter. -/
theorem scalarSolitonL1Psi_pos (n : ℕ) (Y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < scalarSolitonL1Psi n Y δ := by
  exact ENNReal.div_pos_iff.mpr
    ⟨(ENNReal.ofReal_pos.mpr (error_pos n Y hδ)).ne', ENNReal.ofReal_ne_top⟩

/-- At and beyond one quarter the modulus has the permitted infinite value. -/
theorem scalarSolitonL1Psi_eq_top_of_quarter_le (n : ℕ) (Y : ℝ) {δ : ℝ} (hδ : 1 / 4 ≤ δ) :
    scalarSolitonL1Psi n Y δ = (⊤ : ℝ≥0∞) := by
  have hp : 0 < δ := by linarith only [hδ]
  exact ENNReal.div_eq_top.mpr (Or.inl
    ⟨(ENNReal.ofReal_pos.mpr (error_pos n Y hp)).ne',
      ENNReal.ofReal_eq_zero.mpr (by linarith only [hδ])⟩)

/-- The original finite scalar error is bounded by the extended-real modulus. -/
theorem ofReal_scalarSolitonL1Error_le_scalarSolitonL1Psi (n : ℕ) (Y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (scalarSolitonL1Error n Y δ) ≤ scalarSolitonL1Psi n Y δ := by
  apply (ENNReal.le_div_iff_mul_le
    (Or.inr (ENNReal.ofReal_pos.mpr (error_pos n Y hδ)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  have hd : ENNReal.ofReal (1 - 4 * δ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hδ])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (scalarSolitonL1Error n Y δ) from zero_le)

/-- Joint continuity includes the transition to infinity at one quarter. -/
theorem continuousOn_scalarSolitonL1Psi (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => scalarSolitonL1Psi n z.1 z.2) {z | 0 < z.2} := by
  have hn : Continuous (fun z : ℝ × ℝ => ENNReal.ofReal (scalarSolitonL1Error n z.1 z.2)) :=
    ENNReal.continuous_ofReal.comp (continuous_scalarSolitonL1Error n)
  have hd : Continuous (fun z : ℝ × ℝ => ENNReal.ofReal (1 - 4 * z.2)) :=
    ENNReal.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul continuous_snd))
  intro z hz
  have hh : ContinuousAt (fun z : ℝ × ℝ => scalarSolitonL1Psi n z.1 z.2) z :=
    ENNReal.Tendsto.div hn.continuousAt
      (Or.inl (ENNReal.ofReal_pos.mpr (error_pos n z.1 hz)).ne') hd.continuousAt
      (Or.inl ENNReal.ofReal_ne_top)
  exact hh.continuousWithinAt

/-- The modulus tends to zero as its smallness parameter tends to zero. -/
theorem tendsto_scalarSolitonL1Psi_zero (n : ℕ) (Y : ℝ) :
    Tendsto (scalarSolitonL1Psi n Y) (𝓝 0) (𝓝 0) := by
  have hn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_scalarSolitonL1Error_zero n Y)
  have hd : Tendsto (fun δ : ℝ => ENNReal.ofReal (1 - 4 * δ)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun δ : ℝ => ENNReal.ofReal (1 - 4 * δ)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))
    simpa only [mul_zero, sub_zero, ENNReal.ofReal_one] using hc.tendsto 0
  change Tendsto (fun δ => ENNReal.ofReal (scalarSolitonL1Error n Y δ) /
    ENNReal.ofReal (1 - 4 * δ)) (𝓝 0) (𝓝 0)
  simpa only [Function.comp_apply, ENNReal.ofReal_zero, div_one] using
    ENNReal.Tendsto.div hn (Or.inr one_ne_zero) hd (Or.inl ENNReal.one_ne_top)

/-- Smallness is uniform over compact sets of entropy budgets, before any geometry. -/
theorem exists_uniform_scalarSolitonL1Psi_le_on_isCompact (n : ℕ) {B : Set ℝ} (hB : IsCompact B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Y ∈ B, ∀ δ ∈ Ioc (0 : ℝ) η,
      scalarSolitonL1Psi n Y δ ≤ ENNReal.ofReal ε := by
  obtain ⟨d, hd, hbound⟩ := exists_uniform_scalarSolitonL1Error_le_on_isCompact n hB
    (half_pos hε)
  refine ⟨min d (1 / 8), lt_min hd (by norm_num), ?_⟩
  intro Y hY δ hδ
  have hsmall : δ ≤ 1 / 8 := hδ.2.trans (min_le_right _ _)
  have hden : 0 < 1 - 4 * δ := by linarith only [hsmall]
  have he := (hbound Y hY δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩).2
  change ENNReal.ofReal (scalarSolitonL1Error n Y δ) / ENNReal.ofReal (1 - 4 * δ) ≤ _
  rw [← ENNReal.ofReal_div_of_pos hden]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hden).mpr
  have hp := mul_le_mul_of_nonneg_left hsmall hε.le
  nlinarith only [he, hp]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original scalar defect obeys the printed Psi convention for every positive parameter. -/
theorem integral_abs_scalar_defect_le_psi_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T τ₀ Y W δ : ℝ} (hτ₀ : 0 < τ₀)
    (hslab : Icc (T - τ₀) T ⊆ D.carrier) (p : M)
    (hδ : 0 < δ) (hW : W ∈ Icc (-Y) 0)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p)
    (hnear : ∀ τ ∈ Icc (δ * τ₀) τ₀,
      |densityWEntropy (S.base.metric (T - τ)) τ (fun x => K p T x (T - τ)) - W| ≤ δ) :
    ENNReal.ofReal (∫ x, |perelmanDifferentialBracket (S.base.metric (T - τ₀)) τ₀
      (kernelPotential S.base.metric K (T - τ₀) T p) x - W|
      ∂conjugateKernelMeasure S.base.metric K T p (T - τ₀)) ≤
        scalarSolitonL1Psi (Module.finrank ℝ E) Y δ := by
  by_cases hs : δ ≤ 1 / 4
  · exact (ENNReal.ofReal_le_ofReal
      (integral_abs_scalar_defect_le_of_W_near_constant_on_interval_all_dimensions S hinterval
        hregular hflow hK hτ₀ hslab p ⟨hδ, hs⟩ hW hN hnear)).trans
        (ofReal_scalarSolitonL1Error_le_scalarSolitonL1Psi _ Y hδ)
  · rw [scalarSolitonL1Psi_eq_top_of_quarter_le _ Y (le_of_not_ge hs)]
    exact le_top

end RicciFlow.Bamler.Structure
