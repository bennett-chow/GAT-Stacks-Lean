/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSliceChildren
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # From space-time to one slice for the radial defects

Bamler III (arXiv:2009.03243v2, `RF-30-arxiv-2.tex`), proof of `Thm_limit_from_almost_cone`
(line 5785): the identities on one slice follow from the space-time estimates of
`Prop_construction_almost_radial`. This file closes the frozen child
`AlmostConeSliceDefectTransferStatement E k` of `CodimTwoAlmostConeSliceChildren.lean` over
one named child, the uniform one-sided equicontinuity in time of the local defect integrals:

* `AlmostConeSliceDefectSliceEquicontinuityStatement E k` (child, open).

## Proved here

* `LimitRow.radialDefect_continuousOn`: on every band `[T - e⁻¹, T - e]` with `εᵢ ≤ e < 1`
  both radial defects are jointly continuous (`almostRadialPotential_hessian_error_sq_continuousOn`
  and the joint smoothness of the gradient energy).
* `LimitRow.radialDefect_integrable_and_continuousOn`: hence each slice defect is
  `νₛ`-integrable and `s ↦ ∫ D dνₛ` is continuous on the band.
* `almostConeSliceDefectTransfer_of_equicontinuity`: the averaging argument. If
  `Fᵢ(0) ≤ Fᵢ(σ) + ε/2` for `|σ| ≤ η`, then `2η (Fᵢ(0) - ε/2) ≤ ∫_{window} ∫ D dν ≤ η ε`.
* `codimTwoAlmostConeSlice_of_cores'`: the parent over the cores and the new child.

## Refutation check of the frozen child

`SliceConvergence` controls the metric and the curvature radius only at the single time
`T + t` (the kernel floor is on a window). The frozen statement does not carry the chart
cores, so a single-time bound cannot be moved in time from its hypotheses alone; this is why
the time regularity is isolated as a child. The child is true: the curvature radius is
two-sided parabolic (`IsParabolicBoundRadius`), so the cores
`ParabolicInteriorChartBoundStatement`, `ParabolicInteriorChartBoundConjugateStatement` and
`RicciFlowChartMetricFamilyBoundStatement` give uniform space-time `C^m` bounds through the
charts, which make `σ ↦ Fᵢ(σ)` uniformly Lipschitz near `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## Row regularity of the two defects -/

namespace LimitRow

variable {Y : ℝ}

theorem radial_eq_almostRadialPotential (Z : LimitRow.{u} E Y) {k : ℕ}
    (y : Fin k → ℝ → Z.M → ℝ) (s : ℝ) :
    Z.radial y s = almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p y s := by
  funext x
  simp [almostRadialPotential, LimitRow.radial]

/-- Both radial defects are jointly continuous on every band `[T - e⁻¹, T - e]` with
`εᵢ ≤ e < 1`. -/
theorem radialDefect_continuousOn (Z : LimitRow.{u} E Y) {k : ℕ}
    {y : Fin k → ℝ → Z.M → ℝ}
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y) {e : ℝ}
    (he1 : e < 1) (hte : Z.tolerance ≤ e) (F : ℝ → Z.M → ℝ)
    (hF : F = Z.radialHessDefect y ∨ F = Z.radialEnergyDefect y) :
    ContinuousOn (Function.uncurry F)
      (Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) ×ˢ univ) := by
  have htol := Z.tolerance_mem
  have he0 : 0 < e := htol.1.trans_le hte
  have ho := splitting_time_order (T := Z.T) he0 he1 one_pos
  have hstart : splittingStart Z.T Z.tolerance 1 ≤ splittingStart Z.T e 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ htol.1 hte) (sq_nonneg 1)) Z.T
  have hend : splittingEnd Z.T e 1 ≤ splittingEnd Z.T Z.tolerance 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hte (sq_nonneg 1)) Z.T
  have hsub : Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) ⊆
      Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) :=
    Icc_subset_Icc hstart hend
  have htime : Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) ⊆
      Icc (splittingStart Z.T Z.tolerance 1) Z.T :=
    Icc_subset_Icc hstart ho.2.le
  have hbefore : Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) ⊆
      Ico (splittingStart Z.T Z.tolerance 1) Z.T :=
    fun s hs => ⟨hstart.trans hs.1, hs.2.trans_lt ho.2⟩
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  rcases hF with rfl | rfl
  · have h := almostRadialPotential_hessian_error_sq_continuousOn Z.S Z.isSolutionOn
      Z.heatKernel Z.locallySmooth hstart ho.1 ho.2 le_rfl (htime.trans Z.window) hys 1 Z.p
    refine h.congr fun q _ => ?_
    simp only [Function.uncurry, LimitRow.radialHessDefect, radial_eq_almostRadialPotential]
  · have hm := Z.locallySmooth.contMDiffOn.mono (prod_mono htime Subset.rfl)
    have hq := almostRadialPotential_contMDiffOn Z.heatKernel le_rfl hbefore hys 1 Z.p
    have hQ := contMDiffOn_gradient_energy_of_joint_metric_within_normed Z.S.base.metric hm hq
    have h : ContinuousOn (fun q : ℝ × Z.M => |(Z.S.base.metric q.1).inner q.2
        (gradientFun (Z.S.base.metric q.1)
          (almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p y q.1) q.2)
        (gradientFun (Z.S.base.metric q.1)
          (almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p y q.1) q.2) -
        4 * almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p y q.1 q.2|)
        (Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) ×ˢ univ) :=
      (hQ.continuousOn.sub (continuousOn_const.mul hq.continuousOn)).abs
    refine h.congr fun q _ => ?_
    simp only [Function.uncurry, LimitRow.radialEnergyDefect, LimitRow.sliceGradSq,
      radial_eq_almostRadialPotential]

/-- Each slice defect is integrable and its conjugate integral is continuous on the band. -/
theorem radialDefect_integrable_and_continuousOn (Z : LimitRow.{u} E Y) {k : ℕ}
    {y : Fin k → ℝ → Z.M → ℝ}
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y) {e : ℝ}
    (he1 : e < 1) (hte : Z.tolerance ≤ e) (F : ℝ → Z.M → ℝ)
    (hF : F = Z.radialHessDefect y ∨ F = Z.radialEnergyDefect y) :
    (∀ s ∈ Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1),
      Integrable (F s) (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s)) ∧
    ContinuousOn (fun s => ∫ x, F s x ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s)
      (Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1)) := by
  have htol := Z.tolerance_mem
  have he0 : 0 < e := htol.1.trans_le hte
  have ho := splitting_time_order (T := Z.T) he0 he1 one_pos
  have hstart : splittingStart Z.T Z.tolerance 1 ≤ splittingStart Z.T e 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ htol.1 hte) (sq_nonneg 1)) Z.T
  have htime : Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) ⊆
      Icc (splittingStart Z.T Z.tolerance 1) Z.T :=
    Icc_subset_Icc hstart ho.2.le
  have hc := Z.radialDefect_continuousOn hy he1 hte F hF
  refine ⟨fun s hs => ?_, Z.heatKernel.continuousOn_conjugate_moving_integral
    Z.locallySmooth Z.start_lt le_rfl Z.p htime F hc⟩
  have := Z.heatKernel.isProbabilityMeasure_conjugate (htime hs).1 (htime hs).2 le_rfl Z.p
  exact (continuousOn_univ.mp (hc.uncurry_left s hs)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem radialDefect_nonneg (Z : LimitRow.{u} E Y) {k : ℕ} {y : Fin k → ℝ → Z.M → ℝ}
    (F : ℝ → Z.M → ℝ) (hF : F = Z.radialHessDefect y ∨ F = Z.radialEnergyDefect y)
    (s : ℝ) (x : Z.M) : 0 ≤ F s x := by
  rcases hF with rfl | rfl
  · exact normSq0S_nonneg _ _ _ _
  · exact abs_nonneg _

end LimitRow

/-! ## The child and the averaging argument -/

variable (E) in
/-- **Child (uniform one-sided equicontinuity in time of the local defect integrals).**
Bamler III (arXiv:2009.03243v2), proof of `Thm_limit_from_almost_cone` (line 5785), the step
from the space-time estimates of `Prop_construction_almost_radial` to one slice. In the
setting of `AlmostConeSliceDefectTransferStatement`, for every compact `K ⊆ N` and `ε > 0`
there is `η₀ > 0` such that, eventually in `i`, for `|σ| ≤ η₀` the local conjugate integral
of `D_{φ i}` over the chart image of `K` at time `T + t` is at most that at time `T + t + σ`
plus `ε`.

Why true: the curvature radius of `SliceConvergence.radius_lower` is two-sided parabolic, so
on the chart cylinder over a compact neighbourhood of `K` the Shi-type metric bounds
(`RicciFlowChartMetricFamilyBoundStatement`) and the two parabolic interior cores of
`ParabolicInteriorChartBound.lean` bound every space-time derivative of the coordinate
metrics, of the kernel density and of the coordinates uniformly in `i` (the coordinates
through their local `L²` bounds from Prop 12.21 and the density floor). In chart coordinates
`Dᵢ(T + t + σ, Φᵢ z) K(p, T; Φᵢ z, T + t + σ) √det Gᵢ(σ, z)` is then `C¹` in `σ` with
bounds uniform in `i` and `z` in a compact set, so `σ ↦ Fᵢ(σ)` is uniformly Lipschitz on
`[-η₀, η₀]`. -/
def AlmostConeSliceDefectSliceEquicontinuityStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ D : ∀ i, ℝ → (X i).M → ℝ,
      (D = (fun i => (X i).radialHessDefect (y i)) ∨
        D = (fun i => (X i).radialEnergyDefect (y i))) →
      ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ᶠ i in atTop,
        ∀ σ ∈ Icc (-η₀) η₀,
          ∫⁻ x in L.chart i '' K, ENNReal.ofReal (D (φ i) ((X (φ i)).T + t) x)
            ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
              (X (φ i)).p ((X (φ i)).T + t) ≤
          (∫⁻ x in L.chart i '' K, ENNReal.ofReal (D (φ i) ((X (φ i)).T + t + σ) x)
            ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
              (X (φ i)).p ((X (φ i)).T + t + σ)) + ENNReal.ofReal ε

/-- **`AlmostConeSliceDefectTransferStatement`, over the equicontinuity child.** -/
theorem almostConeSliceDefectTransfer_of_equicontinuity (k : ℕ)
    (hC : AlmostConeSliceDefectSliceEquicontinuityStatement.{u} E k) :
    AlmostConeSliceDefectTransferStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L D hD hwin K hK ε hε
  obtain ⟨η₀, hη₀, hev⟩ :=
    hC Y X y hlim hy φ hφ t ht d N g hd L D hD K hK (ε / 2) (half_pos hε)
  have hnt : 0 < -t := neg_pos.mpr ht
  set η : ℝ := min η₀ (-t / 2) with hηdef
  have hη : 0 < η := lt_min hη₀ (half_pos hnt)
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  have hηt : η < -t := (min_le_right _ _).trans_lt (half_lt_self hnt)
  set e : ℝ := min (-t - η) (min (η - t)⁻¹ (1 / 2)) with hedef
  have hηt' : 0 < η - t := by linarith
  have he0 : 0 < e := lt_min (by linarith) (lt_min (inv_pos.mpr hηt') (by norm_num))
  have he1 : e < 1 := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by norm_num))
  have hea : e ≤ -t - η := min_le_left _ _
  have heb : e ≤ (η - t)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have heb' : η - t ≤ e⁻¹ := by
    have := inv_anti₀ he0 heb
    rwa [inv_inv] at this
  have hφt := hφ.tendsto_atTop
  filter_upwards [hev, hφt.eventually (hwin η hη hηt (η * ε) (by positivity)),
    hφt.eventually (hlim.eventually (ge_mem_nhds he0))] with i hi hwi hti
  set Z := X (φ i) with hZ
  have hDZ : D (φ i) = Z.radialHessDefect (y (φ i)) ∨
      D (φ i) = Z.radialEnergyDefect (y (φ i)) := by
    rcases hD with h | h <;> [left; right] <;> rw [h]
  obtain ⟨hint, hcont⟩ :=
    Z.radialDefect_integrable_and_continuousOn (hy (φ i)) he1 hti (D (φ i)) hDZ
  have hnn := Z.radialDefect_nonneg (D (φ i)) hDZ
  have hsub : Icc (Z.T + t - η) (Z.T + t + η) ⊆
      Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) := by
    apply Icc_subset_Icc
    · simp only [splittingStart, one_pow, mul_one]
      linarith
    · simp only [splittingEnd, one_pow, mul_one]
      linarith
  set ν : ℝ → Measure Z.M := fun s =>
    conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s with hν
  set G : ℝ → ℝ := fun s => ∫ x, D (φ i) s x ∂ν s with hG
  set F0 := ∫⁻ x in L.chart i '' K, ENNReal.ofReal (D (φ i) (Z.T + t) x) ∂ν (Z.T + t)
    with hF0
  have hGnn : ∀ s, 0 ≤ G s := fun s => integral_nonneg fun x => hnn s x
  have hbound : ∀ s ∈ Icc (Z.T + t - η) (Z.T + t + η),
      F0 ≤ ENNReal.ofReal (G s + ε / 2) := by
    intro s hs
    have hσ : s - (Z.T + t) ∈ Icc (-η₀) η₀ := by
      constructor <;> linarith [hs.1, hs.2]
    have h1 := hi (s - (Z.T + t)) hσ
    rw [show Z.T + t + (s - (Z.T + t)) = s by ring] at h1
    have h2 : (∫⁻ x in L.chart i '' K, ENNReal.ofReal (D (φ i) s x) ∂ν s) ≤
        ENNReal.ofReal (G s) := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [hG, ofReal_integral_eq_lintegral_ofReal (hint s (hsub hs))
        (Eventually.of_forall fun x => hnn s x)]
    rw [ENNReal.ofReal_add (hGnn s) (half_pos hε).le]
    exact h1.trans (add_le_add_left h2 _)
  have hc0 : Z.T + t ∈ Icc (Z.T + t - η) (Z.T + t + η) := ⟨by linarith, by linarith⟩
  have hfin : F0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound _ hc0)
  set c := F0.toReal with hc
  have hcle : ∀ s ∈ Icc (Z.T + t - η) (Z.T + t + η), c - ε / 2 ≤ G s := by
    intro s hs
    have := ENNReal.toReal_le_of_le_ofReal (by linarith [hGnn s]) (hbound s hs)
    linarith
  have hw : Z.T + t - η ≤ Z.T + t + η := by linarith
  have hGi : IntervalIntegrable G volume (Z.T + t - η) (Z.T + t + η) :=
    (hcont.mono hsub).intervalIntegrable_of_Icc hw
  have hmono := intervalIntegral.integral_mono_on hw intervalIntegrable_const hGi hcle
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hwi' : (∫ s in (Z.T + t - η)..(Z.T + t + η), G s) ≤ η * ε := hwi
  have hcε : c ≤ ε := by
    by_contra hlt
    push Not at hlt
    have : 2 * η * ε < 2 * η * c := mul_lt_mul_of_pos_left hlt (by positivity)
    nlinarith
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hcε

/-! ## The almost-cone slice over the cores and the new child -/

/-- **`CodimTwoAlmostConeSliceStatement` over the two parabolic interior cores, the
Shi-type metric child and the equicontinuity child.** -/
theorem codimTwoAlmostConeSlice_of_cores' {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hheat : RicciFlow.Analysis.Heat.ParabolicInterior.ParabolicInteriorChartBoundStatement.{u} E)
    (hcore :
      RicciFlow.Analysis.Heat.ParabolicInterior.ParabolicInteriorChartBoundConjugateStatement.{u}
        E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E)
    (hC : AlmostConeSliceDefectSliceEquicontinuityStatement.{u} E (codimTwoSplitDim n)) :
    CodimTwoAlmostConeSliceStatement.{u} E n :=
  codimTwoAlmostConeSlice_of_cores hheat hcore hshi
    (almostConeSliceDefectTransfer_of_equicontinuity _ hC)

end RicciFlow.Bamler.Structure
