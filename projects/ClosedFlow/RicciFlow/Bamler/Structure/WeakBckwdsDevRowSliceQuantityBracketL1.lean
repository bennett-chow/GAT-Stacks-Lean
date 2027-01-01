/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityOfLocal

/-! # Window `L¹` smallness of the selfsimilar scalar defect `w - W`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level.

* `weakBckwdsDevRowSliceBracketWindowL1Small'` (proved): the window child
  `WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'` for the bracket defect
  `LimitRow.sliceBracketDefect`, with window length `ρ₁ = 1`. Once `εⱼ ≤ min (-t(z)) (1/3)`, the
  window `[T + t(z) - 1, T + t(z)]` lies in the band `[T - εⱼ⁻¹, T - εⱼ]`, and on each of its
  slices `selfsimilarScalarError` (anchor `𝒩(T - 1²)`, the `scalar_error` field of
  `WeakBckwdsRowHyps.selfsimilar`) is exactly the inner integral, bounded by `εⱼ → 0`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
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

/-- **The bracket defect is window-`L¹` small**: the child
`WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'` for `w - W`, at `ρ₁ = 1`, from the
slicewise `selfsimilarScalarError` bound of the rows. -/
theorem weakBckwdsDevRowSliceBracketWindowL1Small' :
    WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'.{u} E
      (fun _ Z x s => Z.sliceBracketDefect x s) := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ
    p hκ hconv
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  have hi : Tendsto (fun m => L.subsequence (ξ (φ (κ m)))) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop.comp (hlim.1.comp hκ).tendsto_atTop
  have hε : Tendsto (fun m => ε (L.subsequence (ξ (φ (κ m))))) atTop (𝓝 0) :=
    h.tolerance_tendsto.comp hi
  have hmin : (0 : ℝ) < min (min (-((z : R.flow.SpaceTime).time : ℝ)) (1 / 3)) δ :=
    lt_min (lt_min (by linarith [hz.2]) (by norm_num)) hδ
  filter_upwards [hε.eventually (gt_mem_nhds hmin)] with m hm
  set i := L.subsequence (ξ (φ (κ m))) with hidef
  have hεpos : 0 < ε i := h.tolerance_pos i
  have hεt : ε i ≤ -((z : R.flow.SpaceTime).time : ℝ) :=
    hm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε3 : ε i ≤ 1 / 3 := hm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεδ : ε i ≤ δ := hm.le.trans (min_le_right _ _)
  have hinv : (3 : ℝ) ≤ (ε i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hεpos]
    linarith
  have hslice : ∀ σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - 1)
      ((z : R.flow.SpaceTime).time : ℝ),
      ∫⁻ x, ENNReal.ofReal
          |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceBracketDefect x σ|
        ∂(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ ≤
        ENNReal.ofReal (ε i) := by
    intro σ hσ
    have hband : (X i).time + σ ∈
        Icc (splittingStart (X i).time (ε i) 1) (splittingEnd (X i).time (ε i) 1) := by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      constructor <;> linarith [hσ.1, hσ.2, hz.1]
    have hs := (h.selfsimilar i).scalar_error _ hband
    have e1 : (X i).time - ((X i).time + σ) = -σ := by ring
    unfold selfsimilarScalarError at hs
    rw [e1, one_pow] at hs
    exact hs
  calc ∫⁻ σ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1) ((z : R.flow.SpaceTime).time : ℝ),
        ∫⁻ x, ENNReal.ofReal
          |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceBracketDefect x σ|
        ∂(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ ≤
        ∫⁻ _ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1) ((z : R.flow.SpaceTime).time : ℝ),
          ENNReal.ofReal (ε i) := setLIntegral_mono' measurableSet_Icc hslice
    _ = ENNReal.ofReal (ε i) := by
      rw [setLIntegral_const, Real.volume_Icc, sub_sub_cancel, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hεδ

end RicciFlow.Bamler.Structure
