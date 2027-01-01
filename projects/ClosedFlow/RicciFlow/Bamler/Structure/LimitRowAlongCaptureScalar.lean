/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureScalarWindow
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusCurvature

/-! # The scalar child of clause (C) over one generic chart child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
journal 9.21) parts (a), (c).

`limitRowAlongCaptureScalar_of_convergenceChartScalar` proves
`LimitRowAlongCaptureScalarStatement E` (`LimitRowAlongCaptureRoute.lean`) over one child,
`ConvergenceChartScalarStatement`, a statement about an arbitrary atlas member of Theorem 9.31
(no limit rows): along stage chart coordinates `q n → (z, t)`, `t` interior to the limit chart
times, the scalar curvatures of the stage chart metrics at `toCarrier n` converge to that of the
limit chart metric at `z`.

* The window child is `limitRowAlongWindowFamily` (`LimitRowAlongCaptureScalarWindow.lean`).
* The chart child `LimitRowChartScalarStatement E` is proved here from
  `ConvergenceChartScalarStatement`: a slice of a window chart, read in the row manifold, is an
  isometric local diffeomorphism, so it preserves the scalar curvature
  (`LimitRow.metricScalarAt_windowRegularChart_slice`, as
  `LimitRow.curvDerivNorm_windowRegularChart_slice`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

/-- **Child (Theorem 9.31(a), metric line, at moving chart coordinates).** For an atlas member
`K` of Theorem 9.31 (any family `P`, correspondence `C` and retained set `J`), a point `z` of its
limit chart and a time `t` in the interior of the limit chart times, along stage chart
coordinates `q n → (z, t)` the scalar curvatures of the stage chart metrics
`(K.chart n).metric (q n).2` at `K.toCarrier n (q n).1` converge to `R_{g^∞_t}(z)`.

*Why true.* Pick `δ > 0` with `[t - δ, t + δ] ⊆ K.lim.times` and a compact neighbourhood `Q`
of `z`. Eventually `(q n).2 ∈ [t - δ, t + δ]`, `(q n).1 ∈ Q`, and `toCarrier n` is a local
diffeomorphism, so the stage scalar curvature is that of the pull-back
`h_n = (toCarrier n)^* (K.chart n).metric (q n).2` at `(q n).1` (`metricScalarAt_localPull`).
By `K.metric_tendsto` (orders `≤ 2`), `h_n` is `C²`-close to `g^∞_{(q n).2}` on `Q`, uniformly
in the time; the metrics `g^∞_s`, `s ∈ [t - δ, t + δ]`, form a smooth family (the limit chart is
a Ricci flow), so they are uniformly equivalent and `C²`-close to `g^∞_t` on `Q` as `s → t`
(reference swap, `metricDerivNormSupOn_le_of_reference_swap_of_covDerivNorm`). Hence `h_n → g^∞_t`
in `C²(Q)` measured with `g^∞_t`, and `tendsto_metricScalarAt_of_metricDerivNormSupOn` gives the
limit. -/
def ConvergenceChartScalarStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
    (K : ConvergenceChart P C J) (z : K.lim.Carrier) {t : ℝ}, t ∈ interior K.lim.times →
    ∀ q : ℕ → K.lim.Carrier × ℝ, Tendsto q atTop (𝓝 (z, t)) →
      Tendsto (fun n => metricScalarAt ((K.chart n).metric (q n).2) (K.toCarrier n (q n).1))
        atTop (𝓝 (metricScalarAt (K.lim.metric t) z))

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Slices of window-row regular charts preserve the scalar curvature**: the slice at time `t`,
read in `X.M`, is a smooth isometric map from `c.metric t` to `g(T + t)` between manifolds of
dimension `dim E`. -/
theorem LimitRow.metricScalarAt_windowRegularChart_slice [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    (t : c.times) (y : c.Carrier) :
    metricScalarAt (X.S.base.metric (X.T + t)) (show X.M from (c.slice t y).val) =
      metricScalarAt (c.metric t) y := by
  have hz : X.shiftStart < ((c.toSpaceTime (y, t)).time : ℝ) :=
    hlt.trans (c.toSpaceTime (y, t)).time.2.1.2.1
  obtain ⟨ψ, y', ht, hψ, hdim⟩ := X.exists_windowRegularChart_dim a (c.toSpaceTime (y, t)) hz
  have hd : c.dim = Module.finrank ℝ E :=
    (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c ψ t.2 ht hψ.symm).trans hdim
  have hiso := LimitRow.windowRegularChart_slice_inner X a hlt c t
  have hloc := isLocalDiffeomorph_of_isometric (c.metric t) (X.S.base.metric (X.T + t)) hd
    (LimitRow.contMDiff_windowRegularChart_slice X a hlt c t) hiso
  have heq : c.metric t = localPullMetric (X.S.base.metric (X.T + t)) _ hloc := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner]
    exact (hiso x v w).symm
  rw [heq, metricScalarAt_localPull]

variable (E) in
/-- **The chart child `LimitRowChartScalarStatement E`** over the generic chart child. -/
theorem limitRowChartScalar_of_convergenceChartScalar
    (hK : ConvergenceChartScalarStatement.{u, u}) : LimitRowChartScalarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS ns hns K z t ht q W hqev hq
  refine (hK K z ht q hq).congr' ?_
  filter_upwards [hqev] with n hn
  obtain ⟨h, -, hW⟩ := hn
  have key : ∀ w : (limitRowWindow Z φ R M a (some (ns n))).flow.SpaceTime,
      (K.chart n).toSpaceTime (K.toCarrier n (q n).1, ⟨(q n).2, h⟩) = w →
      metricScalarAt ((K.chart n).metric (q n).2) (K.toCarrier n (q n).1) =
        metricScalarAt ((Z (φ (ns n + M))).S.base.metric ((Z (φ (ns n + M))).T + w.time))
          (w.point.val : (Z (φ (ns n + M))).M) := by
    rintro w rfl
    exact (LimitRow.metricScalarAt_windowRegularChart_slice (Z (φ (ns n + M))) a (hlt (ns n))
      (K.chart n) ⟨(q n).2, h⟩ (K.toCarrier n (q n).1)).symm
  exact key (W n) hW

/-- **`LimitRowAlongCaptureScalarStatement E` over the generic chart child.** -/
theorem limitRowAlongCaptureScalar_of_convergenceChartScalar
    (hK : ConvergenceChartScalarStatement.{u, u}) :
    LimitRowAlongCaptureScalarStatement.{u} E :=
  limitRowAlongCaptureScalar_of_children limitRowAlongWindowFamily
    (limitRowChartScalar_of_convergenceChartScalar E hK)

end RicciFlow.Bamler.Structure
