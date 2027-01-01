/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialTransportSplit

/-! # Child (A0) of b2-i, proved: continuity along a static row worldline

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_def_almost_radial` (the radial function
`q = 4τ(f - W) - Σ yⱼ²`), read along a fixed manifold point of a row.

`weakBckwdsDevRowRadialContinuity` proves the frozen `WeakBckwdsDevRowRadialContinuityStatement`
(`WeakBckwdsDevRowRadialTransportSplit.lean`) with no hypotheses.

* `LimitRow.continuousOn_kernel_shift`: on a limit row, `σ ↦ K(p, T; x, T + σ)` is continuous on
  every `[lo, hi]` with `T + lo` after the slab start and `hi < 0` (the earlier-variable
  smoothness `KernelSmoothOn.contMDiff_earlier` of the row kernel on its window).
* `LimitRow.continuousOn_radial_shift`: hence, with positivity of the kernel (`positive`) and
  `T - (T + σ) = -σ > 0`, the radial function is continuous in `σ` at a fixed point, given the
  continuity of the splitting functions.
* For the rows of `WeakBckwdsRowHyps`, eventually `Dⱼ ≥ 3`, so `[-3, t₂]` lies in the window
  `[-Dⱼ, 0]` on which `yⱼ` is smooth (`WeakBckwdsRowHyps.smooth`) and after the kernel start
  (`WeakBckwdsRowHyps.kernel_start`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

/-- **The pole kernel is continuous in the earlier time at a fixed point**, on every
`[lo, hi]` with `T + lo` after the slab start and `hi < 0`. -/
theorem continuousOn_kernel_shift [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    (x : Z.M) {lo hi : ℝ} (hlo : splittingStart Z.T Z.tolerance 1 ≤ Z.T + lo) (hhi : hi < 0) :
    ContinuousOn (fun σ => Z.K Z.p Z.T x (Z.T + σ)) (Icc lo hi) := by
  have hK := Z.kernel _ _ Z.start_lt Z.window
  have hc := (hK.smooth.contMDiff_earlier le_rfl Z.p).continuousOn
  have hf : Continuous (fun σ : ℝ => ((Z.T + σ, x) : ℝ × Z.M)) := by fun_prop
  refine hc.comp hf.continuousOn fun σ hσ => ⟨⟨?_, ?_⟩, mem_univ _⟩
  · linarith [hσ.1]
  · linarith [hσ.2]

/-- **The radial function is continuous in time at a fixed point**, given the continuity of the
splitting functions. -/
theorem continuousOn_radial_shift [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y) {k : ℕ}
    (y : Fin k → ℝ → Z.M → ℝ) (x : Z.M) {lo hi : ℝ}
    (hlo : splittingStart Z.T Z.tolerance 1 ≤ Z.T + lo) (hhi : hi < 0)
    (hy : ∀ i, ContinuousOn (fun σ => y i (Z.T + σ) x) (Icc lo hi)) :
    ContinuousOn (fun σ => Z.radial y (Z.T + σ) x) (Icc lo hi) := by
  have hK := Z.kernel _ _ Z.start_lt Z.window
  have hpos : ∀ σ ∈ Icc lo hi, Z.K Z.p Z.T x (Z.T + σ) ≠ 0 := fun σ hσ =>
    (hK.positive _ _ (by linarith [hσ.1]) (by linarith [hσ.2]) le_rfl Z.p x).ne'
  have hlog : ContinuousOn (fun σ => Real.log (Z.K Z.p Z.T x (Z.T + σ))) (Icc lo hi) :=
    (Z.continuousOn_kernel_shift x hlo hhi).log hpos
  have hlin : ContinuousOn (fun σ : ℝ => 4 * Real.pi * (Z.T - (Z.T + σ))) (Icc lo hi) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.add continuous_id))).continuousOn
  have hlin0 : ∀ σ ∈ Icc lo hi, 4 * Real.pi * (Z.T - (Z.T + σ)) ≠ 0 := fun σ hσ => by
    have : 0 < Z.T - (Z.T + σ) := by linarith [hσ.2]
    positivity
  have hf : ContinuousOn (fun σ => kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p x)
      (Icc lo hi) := by
    unfold kernelPotential
    exact hlog.neg.sub (continuousOn_const.mul (hlin.log hlin0))
  have hsum : ContinuousOn (fun σ => ∑ i, y i (Z.T + σ) x ^ 2) (Icc lo hi) :=
    continuousOn_finsetSum _ fun i _ => (hy i).pow 2
  unfold radial
  exact ((continuousOn_const.mul (continuousOn_const.sub
    (continuous_const.add continuous_id).continuousOn)).mul
    (hf.sub continuousOn_const)).sub hsum

end LimitRow

/-- **Child (A0) of b2-i, proved.** Eventually `Dⱼ ≥ 3`; then the kernel start is
`≤ Tⱼ - Dⱼ ≤ Tⱼ - 3` and `yⱼ` is smooth on `[Tⱼ - Dⱼ, Tⱼ] × M ⊇ [Tⱼ - 3, Tⱼ + t₂] × M`. -/
theorem weakBckwdsDevRowRadialContinuity : WeakBckwdsDevRowRadialContinuityStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD t₂ ht₂
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [(h.window_tendsto.comp hσ).eventually_ge_atTop 3] with j hj x
  have hj' : (3 : ℝ) ≤ D (L.subsequence (ξ j)) := hj
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hy : ∀ k, ContinuousOn (fun σ => y (L.subsequence (ξ j)) k
      ((X (L.subsequence (ξ j))).time + σ) x) (Icc (-3) t₂) := by
    intro k
    have hc := (h.smooth (L.subsequence (ξ j)) k).continuousOn
    have hf : Continuous (fun σ : ℝ =>
        (((X (L.subsequence (ξ j))).time + σ, x) : ℝ × (X (L.subsequence (ξ j))).data.M)) := by
      fun_prop
    refine hc.comp hf.continuousOn fun σ hσ => ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hσ.1]
    · linarith [hσ.2]
  have hstart : splittingStart (X (L.subsequence (ξ j))).time
      ((X (L.subsequence (ξ j))).time - (X (L.subsequence (ξ j))).kernelStart)⁻¹ 1 =
        (X (L.subsequence (ξ j))).kernelStart := by
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    ring
  have hlo : splittingStart (weakBckwdsDevSlabRows h L hξ hD j).T
      (weakBckwdsDevSlabRows h L hξ hD j).tolerance 1 ≤
        (weakBckwdsDevSlabRows h L hξ hD j).T + -3 := by
    change splittingStart (X (L.subsequence (ξ j))).time
      ((X (L.subsequence (ξ j))).time - (X (L.subsequence (ξ j))).kernelStart)⁻¹ 1 ≤
        (X (L.subsequence (ξ j))).time + -3
    rw [hstart]
    linarith
  refine ⟨(weakBckwdsDevSlabRows h L hξ hD j).continuousOn_radial_shift _ x hlo ht₂ hy, ?_⟩
  exact continuousOn_finsetSum _ fun k _ => (hy k).pow 2

end RicciFlow.Bamler.Structure
