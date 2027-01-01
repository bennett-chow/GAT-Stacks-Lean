/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeed
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart
import RicciFlow.Bamler.MetricFlow.ModelChangeTransport
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # An `H_n`-centre of a short backward kernel stays near its base point on a limit row

Bamler II (Inventiones 2023), Lemma 9.19(a) (`Lem_HK_regular_weak`), read on a smooth limit
row. `LimitRow.exists_edist_center_le`: there is `C = C(n)` such that on every limit row, if
`r_Rm(x, t') > r`, `t ≤ t'` lie in the open row slab and `t' - t ≤ r²`, then every
`H_n`-centre `w` of `ν_{x, t'; t}` satisfies
`d_{g_t}(x, w) ≤ C √(t' - t) + √(H_n (t' - t))`.

Proof: the row on the open slab `J = (start, T)` is a metric flow
(`metricFlowOfRicciFlowOn`), `H_n`-concentrated and intrinsic; its identity regular chart in
`ℝ^n` (`regularChartOfRicciFlowOn` after the model change) carries `|Rm| ≤ r⁻²` on the
two-sided curvature-radius cylinder, which contains the backward parabolic neighbourhood
`P(x, t'; r, -(t' - t))`. Lemma 9.19(a)
(`RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt`, `A = 1`) gives
`d_{W₁}(δ_x, ν_t) ≤ C √(t' - t)`; the metric-flow kernel is the smooth conjugate kernel, and the
coupling `W₁` is the dual one (Kantorovich–Rubinstein). With
`d_{W₁}(δ_w, ν_t) ≤ √(H_n (t' - t))` (`IsHnCenter.wassersteinOne_dirac_le`), the triangle
inequality between Dirac masses gives the bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **Short-time `H_n`-centres stay near the base point, under a curvature-radius floor**
(Bamler II, Lemma 9.19(a), on a smooth limit row). There is `C > 0`, depending only on
`n = dim E`, such that on every limit row, for `start < t ≤ t' < T`, `t' - t ≤ r²` and
`r < r_Rm(x, t')`, every `H_n`-centre `w` of `ν_{x, t'; t}` satisfies
`d_{g_t}(x, w) ≤ C √(t' - t) + √(H_n (t' - t))` (as an extended real). -/
theorem LimitRow.exists_edist_center_le [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : ℝ} (Z : LimitRow.{u} E Y) (x : Z.M) {t t' r : ℝ}, 0 < r →
      splittingStart Z.T Z.tolerance 1 < t → t ≤ t' → t' < Z.T → t' - t ≤ r ^ 2 →
      ENNReal.ofReal r < curvatureRadius Z.S x t' → ∀ w : Z.M,
      IsHnCenter Z.S.base.metric Z.K x t' t w →
      riemannianEDistOf (Z.S.base.metric t) x w ≤
        ENNReal.ofReal
          (C * Real.sqrt (t' - t) + Real.sqrt (Hn (Module.finrank ℝ E) * (t' - t))) := by
  obtain ⟨C, hC, hW⟩ := RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt.{u}
    (Module.finrank ℝ E) (bamlerHn (Module.finrank ℝ E)) 1
  refine ⟨C, hC, ?_⟩
  intro Y Z x t t' r hr hst htt' ht'T hgap hrad w hw
  set J : Set ℝ := Ioo (splittingStart Z.T Z.tolerance 1) Z.T with hJdef
  have hJc : OrdConnected J := ordConnected_Ioo
  have hJl : ∀ q ∈ J, ∃ s ∈ J, s < q := fun q hq =>
    ⟨(splittingStart Z.T Z.tolerance 1 + q) / 2, ⟨by linarith [hq.1], by linarith [hq.1, hq.2]⟩,
      by linarith [hq.1]⟩
  have hJs : J ⊆ Z.D.carrier := Ioo_subset_Icc_self.trans Z.window
  have : PreconnectedSpace Z.M := Z.heatKernel.preconnectedSpace Z.start_lt
  have : ConnectedSpace Z.M := { toNonempty := ⟨Z.p⟩ }
  have hflowW := Z.flow.mono Z.window
  have hflowE := Z.flow.mono hJs
  have hKE := Z.kernel.mono hJs
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun q => modelChangedMetric (Z.S.base.metric q)) J :=
    (isRicciFlowOn_modelChanged Z.start_lt hflowW).mono Ioo_subset_Icc_self
  have hKR : IsEvolvingHeatKernelOn (fun q => modelChangedMetric (Z.S.base.metric q)) J
      (Z.K : KernelFunction (ModelChanged E Z.M)) :=
    (isEvolvingHeatKernelOn_modelChanged (Z.kernel.mono Z.window)
      hflowW.metric_local_extension).mono Ioo_subset_Icc_self
  let F := metricFlowOfRicciFlowOn hJc hflowE hKE
  let φ : F.RegularChart := (regularChartOfRicciFlowOn hJc hJl hflowR hKR).mapFlowIsometry
    (modelChangeFlowIsometry hJc hflowE hKE hflowR hKR)
  have htJ : t ∈ J := ⟨hst, htt'.trans_lt ht'T⟩
  have ht'J : t' ∈ J := ⟨hst.trans_le htt', ht'T⟩
  have hcurv : ∀ z ∈ StdParabolic.parabolicNbhd φ.metric (x : ModelChanged E Z.M) t' r
      (-(t' - t)), CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (r ^ 2)⁻¹ := by
    have hrad' : ENNReal.ofReal r <
        curvatureRadius (modelChangedSolution Z.S) (x : ModelChanged E Z.M) t' := by
      rw [curvatureRadius_modelChanged]
      exact hrad
    have hb := isCurvatureRadius_of_lt (modelChangedSolution Z.S) hr hrad'
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    have hq1 : q ∈ uIcc t' (t' + -(t' - t)) := hq
    have e : t' + -(t' - t) = t := by ring
    rw [e, uIcc_of_ge htt'] at hq1
    have hqD : q ∈ Z.D.carrier := hJs ⟨hst.trans_le hq1.1, hq1.2.trans_lt ht'T⟩
    have habs : |q - t'| ≤ r ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hq1.1, hq1.2]
    have h := hb.2 q hqD habs y hy
    change Real.sqrt (normSq0S ((modelChangedSolution Z.S).base.metric q) y 4
      ((modelChangedSolution Z.S).base.rm04 q y)) ≤ (r ^ 2)⁻¹
    rw [← inv_pow]
    exact h
  have hle : (⟨t, htJ⟩ : J) ≤ ⟨t', ht'J⟩ := Subtype.mk_le_mk.2 htt'
  have hcpt : IsCompact (closure {y : ModelChanged E Z.M |
      riemannianEDistOf (φ.metric t') (x : ModelChanged E Z.M) y < ENNReal.ofReal r}) :=
    (show IsCompact (univ : Set (ModelChanged E Z.M)) from isCompact_univ).of_isClosed_subset
      isClosed_closure (subset_univ _)
  have hbound := hW F hJc hJl (isHConcentrated_metricFlowOfRicciFlowOn hJc hflowE hKE)
    (isIntrinsic_metricFlowOfRicciFlowOn hJc hflowE hKE).isAlmostAlwaysIntrinsic φ rfl
    (x : ModelChanged E Z.M) ⟨t, htJ⟩ ⟨t', ht'J⟩ htJ ht'J hle hr (by rw [one_mul]; exact hgap)
    hcpt hcurv
  have hk : F.kernelProbability ⟨t, htJ⟩ ⟨t', ht'J⟩ hle x =
      conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hst.le htt' ht'T.le x :=
    Subtype.ext (metricFlowOfRicciFlowOn_kernel hJc hflowE hKE hle x)
  have heq : wassersteinOnePrimal
      (Measure.dirac (show F.Slice ⟨t, htJ⟩ from x)).toProbabilityMeasure
      (F.kernelProbability ⟨t, htJ⟩ ⟨t', ht'J⟩ hle x) =
      riemannianWassersteinOne (Z.S.base.metric t) (Measure.dirac x).toProbabilityMeasure
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hst.le htt' ht'T.le x) := by
    rw [wassersteinOnePrimal_eq_wassersteinOne, hk]
    rfl
  have hb2 : riemannianWassersteinOne (Z.S.base.metric t) (Measure.dirac x).toProbabilityMeasure
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hst.le htt' ht'T.le x) ≤
      ENNReal.ofReal (C * Real.sqrt (t' - t)) := by
    rw [← heq]
    exact hbound
  have hb3 := ENNReal.toReal_le_of_le_ofReal (by positivity) hb2
  have hc := hw.wassersteinOne_dirac_le Z.heatKernel hst.le ht'T.le
  have h1 := riemannianWassersteinOne_toReal_triangle (Z.S.base.metric t)
    (Measure.dirac x).toProbabilityMeasure
    (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hst.le htt' ht'T.le x)
    (Measure.dirac w).toProbabilityMeasure
  have hne : riemannianEDistOf (Z.S.base.metric t) x w ≠ ⊤ := by
    rw [← riemannianWassersteinOne_dirac_dirac]
    exact riemannianWassersteinOne_ne_top _ _ _
  rw [riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm (Z.S.base.metric t)
    (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel hst.le htt' ht'T.le x)] at h1
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure
