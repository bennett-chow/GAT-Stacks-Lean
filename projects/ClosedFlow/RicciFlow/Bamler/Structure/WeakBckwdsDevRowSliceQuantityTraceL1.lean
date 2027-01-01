/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityOfLocal
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectTrace

/-! # Window `L¹` smallness of the trace defect `τ(R + Δf) - n/2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level.

* `weakBckwdsDevRowSliceTraceWindowL1Small'` (proved): the window child
  `WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'` for the trace defect
  `LimitRow.sliceTraceDefect`, with window length `ρ₁ = 1`. Once `Dⱼ ≥ 3` and `εⱼ` is small, the
  window `[T + t(z) - 1, T + t(z)]` lies in the kernel slab and in the band
  `[T - εⱼ⁻¹, T - εⱼ]` of the tensor error `selfsimilarTensorError ≤ εⱼ`
  (`WeakBckwdsRowHyps.selfsimilar`). Pointwise, with `τ = -σ ≤ 3` and `a > 0`,
  `|τ(R + Δf) - n/2| ≤ a + (3n/a) τ|Ric + ∇²f - g/(2τ)|²`
  (trace Cauchy-Schwarz `ricciHessian_shift_trace_sq_le` and `|d| ≤ a + d²/a`), so the window
  integral is at most `a + (3n/a) εⱼ`; take `a = δ/2`.
* `LimitRow.lintegral_abs_sliceTraceDefect_le` (proved): the one-slice estimate.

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
open DifferentialGeometry.Geometry.Connection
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

private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : MeasurableSpace Z.M := borel _
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : BorelSpace Z.M := ⟨rfl⟩

/-- The real inequality behind the trace estimate: if `(A - n/(2τ))² ≤ n N`, `0 < τ ≤ 3`,
`N ≥ 0` and `a > 0`, then `|τA - n/2| ≤ a + (3n/a) (τN)`. -/
theorem abs_trace_defect_le_of_sq_le {n τ A N a : ℝ} (hτ : 0 < τ) (hτ3 : τ ≤ 3) (hn : 0 ≤ n)
    (hN : 0 ≤ N) (ha : 0 < a) (hsq : (A - 1 / (2 * τ) * n) ^ 2 ≤ n * N) :
    |τ * A - n / 2| ≤ a + 3 * n / a * (τ * N) := by
  have hd : τ * A - n / 2 = τ * (A - 1 / (2 * τ) * n) := by
    field_simp
  have h2 : (τ * A - n / 2) ^ 2 ≤ 3 * n * (τ * N) := by
    rw [hd, mul_pow]
    have h1 : τ ^ 2 * (A - 1 / (2 * τ) * n) ^ 2 ≤ τ ^ 2 * (n * N) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg τ)
    have hnN : 0 ≤ n * N := mul_nonneg hn hN
    have h5 : τ * (τ * (n * N)) ≤ 3 * (τ * (n * N)) :=
      mul_le_mul_of_nonneg_right hτ3 (mul_nonneg hτ.le hnN)
    nlinarith [h1, h5]
  have h3 : a * |τ * A - n / 2| ≤ a ^ 2 + (τ * A - n / 2) ^ 2 := by
    nlinarith [sq_nonneg (|τ * A - n / 2| - a), sq_abs (τ * A - n / 2),
      abs_nonneg (τ * A - n / 2)]
  have h4 : a * (a + 3 * n / a * (τ * N)) = a ^ 2 + 3 * n * (τ * N) := by
    field_simp
  refine le_of_mul_le_mul_left ?_ ha
  rw [h4]
  linarith

namespace LimitRow

variable {Y : ℝ}

/-- The slice density `∫ τ|Ric + ∇²f - g/(2τ)|² dν` at time `t`, `τ = T - t`, of the tensor error
`selfsimilarTensorError` of a limit row. -/
def sliceTensorErrorDensity (Z : LimitRow.{u} E Y) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((Z.T - t) * normSq0S (Z.S.base.metric t) x 2
      (metricRicciAt (Z.S.base.metric t) x +
        hessTensorAt (Z.S.base.metric t) (kernelPotential Z.S.base.metric Z.K t Z.T Z.p) x -
        (1 / (2 * (Z.T - t))) • metricTensor0S (Z.S.base.metric t) x))
    ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t

/-- **One slice of the window**: if the slice `T + σ < T` lies in the kernel slab of a limit row,
`-σ ≤ 3` and `a > 0`, then `∫ |τ(R + Δf) - n/2| dν ≤ a + (3n/a) ∫ τ|Ric + ∇²f - g/(2τ)|² dν`. -/
theorem lintegral_abs_sliceTraceDefect_le (Z : LimitRow.{u} E Y) {σ a : ℝ}
    (hlo : splittingStart Z.T Z.tolerance 1 ≤ Z.T + σ) (hσ : σ < 0) (hσ3 : -σ ≤ 3)
    (ha : 0 < a) :
    ∫⁻ x, ENNReal.ofReal |Z.sliceTraceDefect x σ| ∂Z.sliceKernelMeasure σ ≤
      ENNReal.ofReal a + ENNReal.ofReal (3 * (Module.finrank ℝ E : ℝ) / a) *
        Z.sliceTensorErrorDensity (Z.T + σ) := by
  have hhi : Z.T + σ ≤ Z.T := by linarith
  have hP : IsProbabilityMeasure (Z.sliceKernelMeasure σ) :=
    Z.kernel.isProbabilityMeasure_conjugate Z.interval (Z.window ⟨hlo, hhi⟩)
      (Z.window ⟨hlo.trans hhi, le_rfl⟩) hhi Z.p
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p) :=
    kernelPotential_contMDiff Z.heatKernel hlo (by linarith) le_rfl Z.p
  have hτ : 0 < Z.T - (Z.T + σ) := by linarith
  have hτ3 : Z.T - (Z.T + σ) ≤ 3 := by linarith
  have hpt : ∀ x, ENNReal.ofReal |Z.sliceTraceDefect x σ| ≤
      ENNReal.ofReal a + ENNReal.ofReal (3 * (Module.finrank ℝ E : ℝ) / a) *
        ENNReal.ofReal ((Z.T - (Z.T + σ)) * normSq0S (Z.S.base.metric (Z.T + σ)) x 2
          (metricRicciAt (Z.S.base.metric (Z.T + σ)) x +
            hessTensorAt (Z.S.base.metric (Z.T + σ))
              (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p) x -
            (1 / (2 * (Z.T - (Z.T + σ)))) • metricTensor0S (Z.S.base.metric (Z.T + σ)) x)) := by
    intro x
    have hsq := ricciHessian_shift_trace_sq_le (Z.S.base.metric (Z.T + σ)) hf
      (1 / (2 * (Z.T - (Z.T + σ)))) x
    have hN := normSq0S_nonneg (Z.S.base.metric (Z.T + σ)) x 2
      (metricRicciAt (Z.S.base.metric (Z.T + σ)) x +
        hessTensorAt (Z.S.base.metric (Z.T + σ))
          (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p) x -
        (1 / (2 * (Z.T - (Z.T + σ)))) • metricTensor0S (Z.S.base.metric (Z.T + σ)) x)
    have hd : Z.sliceTraceDefect x σ = (Z.T - (Z.T + σ)) *
        (metricScalarAt (Z.S.base.metric (Z.T + σ)) x +
          laplacian (LeviCivita (Z.S.base.metric (Z.T + σ))) (Z.S.base.metric (Z.T + σ))
            (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p) x) -
        (Module.finrank ℝ E : ℝ) / 2 := by
      unfold sliceTraceDefect sliceLaplacian
      ring
    have hc : 0 ≤ 3 * (Module.finrank ℝ E : ℝ) / a := by positivity
    rw [← ENNReal.ofReal_mul hc]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    rw [hd]
    exact abs_trace_defect_le_of_sq_le hτ hτ3 (Nat.cast_nonneg _) hN ha hsq
  calc ∫⁻ x, ENNReal.ofReal |Z.sliceTraceDefect x σ| ∂Z.sliceKernelMeasure σ ≤
        ∫⁻ x, (ENNReal.ofReal a + ENNReal.ofReal (3 * (Module.finrank ℝ E : ℝ) / a) *
          ENNReal.ofReal ((Z.T - (Z.T + σ)) * normSq0S (Z.S.base.metric (Z.T + σ)) x 2
            (metricRicciAt (Z.S.base.metric (Z.T + σ)) x +
              hessTensorAt (Z.S.base.metric (Z.T + σ))
                (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p) x -
              (1 / (2 * (Z.T - (Z.T + σ)))) • metricTensor0S (Z.S.base.metric (Z.T + σ)) x)))
          ∂Z.sliceKernelMeasure σ := lintegral_mono hpt
    _ = ENNReal.ofReal a + ENNReal.ofReal (3 * (Module.finrank ℝ E : ℝ) / a) *
        Z.sliceTensorErrorDensity (Z.T + σ) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl

end LimitRow

/-- **The trace defect is window-`L¹` small**: the child
`WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'` for `τ(R + Δf) - n/2`, at `ρ₁ = 1`, from
the tensor error bound `selfsimilarTensorError ≤ εⱼ` of the rows. -/
theorem weakBckwdsDevRowSliceTraceWindowL1Small' :
    WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'.{u} E
      (fun _ Z x s => Z.sliceTraceDefect x s) := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ
    p hκ hconv
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  have hi : Tendsto (fun m => L.subsequence (ξ (φ (κ m)))) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop.comp (hlim.1.comp hκ).tendsto_atTop
  have hε : Tendsto (fun m => ε (L.subsequence (ξ (φ (κ m))))) atTop (𝓝 0) :=
    h.tolerance_tendsto.comp hi
  set a : ℝ := δ / 2 with ha_def
  have ha : 0 < a := by positivity
  set c : ℝ := 3 * (Module.finrank ℝ E : ℝ) / a with hc_def
  have hc : 0 ≤ c := by positivity
  have hmin : (0 : ℝ) < min (min (-((z : R.flow.SpaceTime).time : ℝ)) (1 / 3)) (a / (c + 1)) :=
    lt_min (lt_min (by linarith [hz.2]) (by norm_num)) (by positivity)
  filter_upwards [hε.eventually (gt_mem_nhds hmin),
    (h.window_tendsto.comp hi).eventually_ge_atTop 3] with m hm hDm
  set i := L.subsequence (ξ (φ (κ m))) with hidef
  have hDi : (3 : ℝ) ≤ D i := hDm
  have hεpos : 0 < ε i := h.tolerance_pos i
  have hεt : ε i ≤ -((z : R.flow.SpaceTime).time : ℝ) :=
    hm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε3 : ε i ≤ 1 / 3 := hm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεa : ε i ≤ a / (c + 1) := hm.le.trans (min_le_right _ _)
  have hinv : (3 : ℝ) ≤ (ε i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hεpos]
    linarith
  have hks := h.kernel_start i
  have hband : ∀ σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - 1)
      ((z : R.flow.SpaceTime).time : ℝ),
      (X i).time + σ ∈
        Icc (splittingStart (X i).time (ε i) 1) (splittingEnd (X i).time (ε i) 1) := by
    intro σ hσ
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith [hσ.1, hσ.2, hz.1]
  have hslice : ∀ σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - 1)
      ((z : R.flow.SpaceTime).time : ℝ),
      ∫⁻ x, ENNReal.ofReal
          |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceTraceDefect x σ|
        ∂(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ ≤
        ENNReal.ofReal a + ENNReal.ofReal c *
          (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceTensorErrorDensity
            ((X i).time + σ) := by
    intro σ hσ
    refine LimitRow.lintegral_abs_sliceTraceDefect_le _ ?_ ?_ ?_ ha
    · change splittingStart (X i).time ((X i).time - (X i).kernelStart)⁻¹ 1 ≤ (X i).time + σ
      simp only [splittingStart, inv_inv, one_pow, mul_one]
      linarith [hσ.1, hz.1]
    · linarith [hσ.2, hz.2]
    · linarith [hσ.1, hz.1]
  have htensor : ∫⁻ s in Icc (splittingStart (X i).time (ε i) 1) (splittingEnd (X i).time (ε i) 1),
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceTensorErrorDensity s ≤
        ENNReal.ofReal (ε i) := (h.selfsimilar i).tensor_error
  have hshift : ∫⁻ σ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1)
      ((z : R.flow.SpaceTime).time : ℝ),
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceTensorErrorDensity ((X i).time + σ) ≤
        ENNReal.ofReal (ε i) := by
    refine le_trans (lintegral_mono_set (t := (fun σ => (X i).time + σ) ⁻¹'
      Icc (splittingStart (X i).time (ε i) 1) (splittingEnd (X i).time (ε i) 1))
      (fun σ hσ => hband σ hσ)) ?_
    rw [(measurePreserving_add_left volume (X i).time).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft (X i).time)]
    exact htensor
  calc ∫⁻ σ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1) ((z : R.flow.SpaceTime).time : ℝ),
        ∫⁻ x, ENNReal.ofReal
          |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceTraceDefect x σ|
        ∂(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ ≤
        ∫⁻ σ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1) ((z : R.flow.SpaceTime).time : ℝ),
          (ENNReal.ofReal a + ENNReal.ofReal c *
            (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceTensorErrorDensity
              ((X i).time + σ)) := setLIntegral_mono' measurableSet_Icc hslice
    _ = ENNReal.ofReal a + ENNReal.ofReal c *
          ∫⁻ σ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1)
            ((z : R.flow.SpaceTime).time : ℝ),
            (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceTensorErrorDensity
              ((X i).time + σ) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
        sub_sub_cancel, ENNReal.ofReal_one, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal c * ENNReal.ofReal (ε i) :=
      by gcongr
    _ = ENNReal.ofReal (a + c * ε i) := by
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add ha.le (by positivity)]
    _ ≤ ENNReal.ofReal δ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hc1 : 0 < c + 1 := by linarith
      have h1 : ε i * (c + 1) ≤ a := (le_div_iff₀ hc1).1 hεa
      have h2 : c * ε i ≤ a := by nlinarith
      linarith

end RicciFlow.Bamler.Structure
