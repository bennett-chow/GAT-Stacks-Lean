/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityOfLocal

/-! # Window `L¹` smallness of the scaled scalar curvature `τR`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`R∞ = 0`), at the row level.

* `weakBckwdsDevRowSliceScalarWindowL1Small'` (proved): the window child
  `WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'` for `LimitRow.sliceScalarDefect`, with
  window length `ρ₁ = 1`. Once `Dⱼ ≥ 3` and `εⱼ ≤ min (-t(z)) (1/3)`, every slice of the window
  `[T + t(z) - 1, T + t(z)]` lies in the band and in the kernel slab, `ν` is a probability
  measure there, and the scale-normalized almost-static bounds `R ≥ -εⱼ`, `∫ R dν ≤ εⱼ`
  (`WeakBckwdsRowHyps.static`) give `|τR| ≤ 3 (R + 2εⱼ)`, so `∫ |τR| dν ≤ 9 εⱼ`.
* `LimitRow.lintegral_abs_sliceScalarDefect_le` (proved): the one-slice estimate
  `∫ |τR| dν ≤ 9 e` for a slab slice with `|σ| ≤ 3`, `R ≥ -e` and `∫ R dν ≤ e`.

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

private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : MeasurableSpace Z.M := borel _
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : BorelSpace Z.M := ⟨rfl⟩

/-- **One slice of the window**: if the slice `T + σ ≤ T` lies in the kernel slab of a limit
row, `|σ| ≤ 3`, `0 ≤ e`, `R ≥ -e` on it and `∫ R dν ≤ e`, then `∫ |τR| dν ≤ 9 e`, since
`|τR| ≤ 3 |R| ≤ 3 (R + 2e)` pointwise and `ν` is a probability measure. -/
theorem LimitRow.lintegral_abs_sliceScalarDefect_le {Y : ℝ} (Z : LimitRow.{u} E Y) {σ e : ℝ}
    (hlo : splittingStart Z.T Z.tolerance 1 ≤ Z.T + σ) (hhi : Z.T + σ ≤ Z.T)
    (hσ3 : |-σ| ≤ 3) (he : 0 ≤ e)
    (hup : ∫ x, metricScalarAt (Z.S.base.metric (Z.T + σ)) x ∂Z.sliceKernelMeasure σ ≤ e)
    (hlow : ∀ x, -e ≤ metricScalarAt (Z.S.base.metric (Z.T + σ)) x) :
    ∫⁻ x, ENNReal.ofReal |Z.sliceScalarDefect x σ| ∂Z.sliceKernelMeasure σ ≤
      ENNReal.ofReal (9 * e) := by
  have hP : IsProbabilityMeasure (Z.sliceKernelMeasure σ) :=
    Z.kernel.isProbabilityMeasure_conjugate Z.interval (Z.window ⟨hlo, hhi⟩)
      (Z.window ⟨hlo.trans hhi, le_rfl⟩) hhi Z.p
  have hRc : Continuous (fun x => metricScalarAt (Z.S.base.metric (Z.T + σ)) x) :=
    (metricScalar_smooth _).continuous
  have hRi : Integrable (fun x => metricScalarAt (Z.S.base.metric (Z.T + σ)) x)
      (Z.sliceKernelMeasure σ) :=
    hRc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x, |Z.sliceScalarDefect x σ| ≤
      3 * (metricScalarAt (Z.S.base.metric (Z.T + σ)) x + 2 * e) := by
    intro x
    have hx := hlow x
    have hR : |metricScalarAt (Z.S.base.metric (Z.T + σ)) x| ≤
        metricScalarAt (Z.S.base.metric (Z.T + σ)) x + 2 * e := by
      rw [abs_le]
      constructor <;> linarith
    unfold LimitRow.sliceScalarDefect
    rw [abs_mul]
    exact mul_le_mul hσ3 hR (abs_nonneg _) (by norm_num)
  have hnn : ∀ x, 0 ≤ 3 * (metricScalarAt (Z.S.base.metric (Z.T + σ)) x + 2 * e) :=
    fun x => (abs_nonneg _).trans (hpt x)
  have hint : Integrable
      (fun x => 3 * (metricScalarAt (Z.S.base.metric (Z.T + σ)) x + 2 * e))
      (Z.sliceKernelMeasure σ) := (hRi.add (integrable_const _)).const_mul 3
  have hc : ∫ _x, 2 * e ∂Z.sliceKernelMeasure σ = 2 * e := by simp
  calc ∫⁻ x, ENNReal.ofReal |Z.sliceScalarDefect x σ| ∂Z.sliceKernelMeasure σ ≤
        ∫⁻ x, ENNReal.ofReal
          (3 * (metricScalarAt (Z.S.base.metric (Z.T + σ)) x + 2 * e))
          ∂Z.sliceKernelMeasure σ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x, 3 * (metricScalarAt (Z.S.base.metric (Z.T + σ)) x + 2 * e)
          ∂Z.sliceKernelMeasure σ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
    _ ≤ ENNReal.ofReal (9 * e) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add hRi (integrable_const _), hc]
        linarith

/-- **The scaled scalar curvature is window-`L¹` small**: the child
`WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'` for `τR`, at `ρ₁ = 1`, from the
scale-normalized almost-static scalar bounds of the rows. -/
theorem weakBckwdsDevRowSliceScalarWindowL1Small' :
    WeakBckwdsDevRowSliceQuantityWindowL1SmallStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s) := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ
    p hκ hconv
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  have hi : Tendsto (fun m => L.subsequence (ξ (φ (κ m)))) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop.comp (hlim.1.comp hκ).tendsto_atTop
  have hε : Tendsto (fun m => ε (L.subsequence (ξ (φ (κ m))))) atTop (𝓝 0) :=
    h.tolerance_tendsto.comp hi
  have hmin : (0 : ℝ) < min (min (-((z : R.flow.SpaceTime).time : ℝ)) (1 / 3)) (δ / 9) :=
    lt_min (lt_min (by linarith [hz.2]) (by norm_num)) (by positivity)
  filter_upwards [hε.eventually (gt_mem_nhds hmin),
    (h.window_tendsto.comp hi).eventually_ge_atTop 3] with m hm hDm
  set i := L.subsequence (ξ (φ (κ m))) with hidef
  have hDi : (3 : ℝ) ≤ D i := hDm
  have hεpos : 0 < ε i := h.tolerance_pos i
  have hεt : ε i ≤ -((z : R.flow.SpaceTime).time : ℝ) :=
    hm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε3 : ε i ≤ 1 / 3 := hm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεδ : ε i ≤ δ / 9 := hm.le.trans (min_le_right _ _)
  have hinv : (3 : ℝ) ≤ (ε i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hεpos]
    linarith
  have hks := h.kernel_start i
  have hslice : ∀ σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - 1)
      ((z : R.flow.SpaceTime).time : ℝ),
      ∫⁻ x, ENNReal.ofReal
          |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceScalarDefect x σ|
        ∂(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ ≤
        ENNReal.ofReal (9 * ε i) := by
    intro σ hσ
    have hband : (X i).time + σ ∈
        Icc (splittingStart (X i).time (ε i) 1) (splittingEnd (X i).time (ε i) 1) := by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      constructor <;> linarith [hσ.1, hσ.2, hz.1]
    have hup := (h.static i).scalar_upper _ hband
    simp only [one_pow, one_mul] at hup
    refine LimitRow.lintegral_abs_sliceScalarDefect_le _ ?_ ?_ ?_ hεpos.le hup ?_
    · change splittingStart (X i).time ((X i).time - (X i).kernelStart)⁻¹ 1 ≤ (X i).time + σ
      simp only [splittingStart, inv_inv, one_pow, mul_one]
      linarith [hσ.1, hz.1]
    · change (X i).time + σ ≤ (X i).time
      linarith [hσ.2, hz.2]
    · rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2, hz.1, hz.2]
    · intro x
      have hlow := (h.static i).scalar_lower _ hband x
      simp only [inv_one, one_pow, mul_one] at hlow
      exact hlow
  calc ∫⁻ σ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1) ((z : R.flow.SpaceTime).time : ℝ),
        ∫⁻ x, ENNReal.ofReal
          |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceScalarDefect x σ|
        ∂(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).sliceKernelMeasure σ ≤
        ∫⁻ _ in Icc (((z : R.flow.SpaceTime).time : ℝ) - 1) ((z : R.flow.SpaceTime).time : ℝ),
          ENNReal.ofReal (9 * ε i) := setLIntegral_mono' measurableSet_Icc hslice
    _ = ENNReal.ofReal (9 * ε i) := by
      rw [setLIntegral_const, Real.volume_Icc, sub_sub_cancel, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure
