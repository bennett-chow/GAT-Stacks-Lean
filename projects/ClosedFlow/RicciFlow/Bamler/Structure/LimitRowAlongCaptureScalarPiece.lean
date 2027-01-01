/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureRoute
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusClauses
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof

/-! # The scalar child of clause (C) over a window child and a chart child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
journal 9.21) parts (a), (c), Definition 9.30 (journal 9.20); Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2` (l.5946–5949).

`limitRowAlongCaptureScalar_of_children` proves `LimitRowAlongCaptureScalarStatement E`
(`LimitRowAlongCaptureRoute.lean`) over two children:

* `LimitRowAlongWindowFamilyStatement E` (**window transfer**): row points converging within
  `C` along `κ` to a point `p` at a negative time are, along a far tail `M`, a window family of
  `(φ ∘ κ, M)` on `(t(p) - 1, 0)` converging within the window correspondence, in a window
  `Setting`;
* `LimitRowChartScalarStatement E` (**scalar curvature through a convergence chart**): if the
  stage chart coordinates `q n` of window points converge to `(z, t)` in an atlas member `K`,
  the row scalar curvatures at those points converge to `R_{g^∞_t}(z)`.

*The assembly.* The radius floor `r_Rm ≥ r₀` along the window family gives the bounds of
Definition 9.30 (`limitRowWindowChartRealization`), so the limit point lies in `ℛ*` of the
window of `φ ∘ κ` (`isSmoothAt_of_eventually_chart_bounds`). Lemma 9.23 in its uniform form
(`uniformChartAt_of_export`) gives an atlas member `K` along a subsequence `ns` whose limit
chart contains it; Theorem 9.31(c) (`ConvergenceChart.convergesIff_self`) writes the window
points as stage chart points with coordinates converging to the chart coordinates `(z, t)`;
the chart child gives the scalar curvature, and the limit chart, lifted to `R`, is the regular
chart of the conclusion. No `ℛ ⊆ ℛ*` statement is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (window transfer).** Row points `x j` of `Z (φ (κ j))` at the relative times
`τ j`, converging within `C` (reindexed along `κ`) to a point `p` of the limit with
`t(p) < 0`, are along a far tail `M` a window family of `(φ ∘ κ, M)` on `(t(p) - 1, 0)`: the
tail slabs start below `t(p) - 1`, the window `Setting` holds, and the window family `X` has
limit point `p`, converges within the window correspondence, and its `k`-th point is `x (k + M)`
at the time `τ (k + M)`.

*Why true.* `IsLimitRowSlabLimit.exists_setting_restrict` for the subsequence
(`isLimitRowSlabLimit_subseq`) gives the tails with the `Setting`; since `τ j → t(p)`, a far
tail has `τ (k + M) ∈ (t(p) - 1, 0)`; convergence within `C` passes to the tail
(`comp_strictMono`) and to the window (`restrictCorrespondence_pointConvergesWithin_of_mem`),
and is transported to the window correspondence of the subsequence as in
`selbr_window_reindex` (`selbr_window_transport_symm`). -/
def LimitRowAlongWindowFamilyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (τ : ℕ → ℝ) (x : ∀ j, (Z (φ (κ j))).M)
        (p : R.flow.SpaceTime), (p.time : ℝ) < 0 → LimitRowAlongPointsConverge C κ τ x p →
      ∃ M : ℕ, (∀ j, (Z (φ (κ (j + M)))).shiftStart < (p.time : ℝ) - 1) ∧
        Setting (limitRowWindow Z (φ ∘ κ) R M ((p.time : ℝ) - 1))
          (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            ((p.time : ℝ) - 1)) (∅ ∩ Ioo ((p.time : ℝ) - 1) 0)
          (bamlerHn (Module.finrank ℝ E)) ∧
        ∃ X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M ((p.time : ℝ) - 1) o).flow.SpaceTime,
          (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = p ∧
          (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            ((p.time : ℝ) - 1)).PointConvergesWithin (fun o => (X o).time)
            (fun o => (X o).point) (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) ∧
          ∀ k, ((X (some k)).time : ℝ) = τ (k + M) ∧
            ((X (some k)).point.val : (Z (φ (κ (k + M)))).M) = x (k + M)

variable (E) in
/-- **Child (scalar curvature through an atlas member; Theorem 9.31(a), metric line).** On a
window `(a, 0)` of a tail `M` of `φ` with its `Setting`, let `K` be an atlas member along a
subsequence `ns`, `z` a point of its limit chart and `t` an interior chart time. If window points
`W n` are, eventually, the stage chart points of chart coordinates `q n → (z, t)`, then the
scalar curvatures of the rows at `W n` (untranslated time `T + t(W n)`) converge to
`R_{g^∞_t}(z)`.

*Why true.* The stage chart of `K` is static in the row manifold
(`LimitRow.eventually_windowRegularChart_slice_eq`) and its slices are isometric immersions of
the stage metrics into `g(T + ·)` of the row (as in
`LimitRow.curvDerivNorm_windowRegularChart_slice`), so the row scalar curvature at `W n` is
that of the pull-back `(toCarrier n)^* g^n_{s_n}` at `y_n`, `q n = (y_n, s_n)`. By
`ConvergenceChart.metric_tendsto` these pull-backs are `C²`-close to `g^∞_{s}` on a compact
neighbourhood of `z`, uniformly for `s` in a compact window about `t` inside the chart times;
the scalar curvature is continuous in the two-jet of the metric
(`exists_abs_metricScalarAt_sub_le`), and `(y, s) ↦ R_{g^∞_s}(y)` is continuous (the chart's
Ricci flow is smooth on the interior of its times). -/
def LimitRowChartScalarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (ns : ℕ → ℕ), StrictMono ns →
      ∀ (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map ns))
          ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map ns))
          (∅ ∩ Ioo a 0))
        (z : K.lim.Carrier) (t : ℝ), t ∈ interior K.lim.times →
      ∀ (q : ℕ → K.lim.Carrier × ℝ)
        (W : ∀ n, (limitRowWindow Z φ R M a (some (ns n))).flow.SpaceTime),
        (∀ᶠ n in atTop, ∃ h : (q n).2 ∈ (K.chart n).times, (q n).2 ∈ K.lim.times ∧
          (K.chart n).toSpaceTime (K.toCarrier n (q n).1, ⟨(q n).2, h⟩) = W n) →
        Tendsto q atTop (𝓝 (z, t)) →
        Tendsto (fun n => metricScalarAt
            ((Z (φ (ns n + M))).S.base.metric ((Z (φ (ns n + M))).T + (W n).time))
            ((W n).point.val : (Z (φ (ns n + M))).M)) atTop
          (𝓝 (metricScalarAt (K.lim.metric t) z))

/-- **`LimitRowAlongCaptureScalarStatement E` over the window and chart children.** -/
theorem limitRowAlongCaptureScalar_of_children
    (hwin : LimitRowAlongWindowFamilyStatement.{u} E)
    (hchart : LimitRowChartScalarStatement.{u} E) :
    LimitRowAlongCaptureScalarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS r₀ hr₀ κ hκ τ x hrad p hpa hp1 hp0 hconv
  obtain ⟨M', hlt', hS', X, hX0, hXc, hXk⟩ := hwin Y Z hlim φ R C hZ κ hκ τ x p hp0 hconv
  have hR : R.times = Iic 0 := hZ.2.1
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  -- the radius floor along the window family
  have hfloor : ∀ k, ENNReal.ofReal r₀ ≤ curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time) := fun k => by
    have h := hrad (k + M')
    rw [← (hXk k).1, ← (hXk k).2] at h
    exact h
  have hpos : 0 < liminf (fun k => curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time)) atTop :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr₀)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealization Y Z hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence Z φ R C κ) hZ' ((p.time : ℝ) - 1) M' hS' X hXc hpos
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(X o).time, (X o).time.2⟩
  have hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M' ((p.time : ℝ) - 1))
      (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) hS'.ordConnected_times hIn
      hS'.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds X hXc (limitRowWindow_htop (X none)) hr hα hc
  -- an atlas member at the limit point (Lemma 9.23, uniform form)
  obtain ⟨Wn, hWn, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1))
    (C := limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M'
      ((p.time : ℝ) - 1))
    (J := ∅ ∩ Ioo ((p.time : ℝ) - 1) 0) _ _ _ (lemma923_chart_uniform_bounded hS' _ _ _)
    (X none) hsm (limitRowWindow_htop (X none))
  obtain ⟨ns, hns, K, hcover, hbelow⟩ := hcharts id strictMono_id
  have hm : StrictMono (id ∘ ns) := strictMono_id.comp hns
  obtain ⟨⟨zc, s⟩, hzs⟩ := hcover (mem_of_mem_nhds hWn)
  obtain ⟨s', hs', hts⟩ := hbelow (K.lim.toSpaceTime (zc, s)) ⟨(zc, s), rfl⟩
  have hti := K.mem_interior_times (hS'.comp_strictMono hm) zc s.2 (hS'.fullyDefined none hs')
    hts
  -- Theorem 9.31(c): the window points are stage chart points
  have hext : (fun o : Option ℕ => X (o.map ns)) = extend
      (P := fun o : Option ℕ => limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) (o.map ns))
      (K.lim.toSpaceTime (zc, s)) (fun k => X (some (ns k))) := by
    funext o
    cases o with
    | none => exact hzs.symm
    | some k => rfl
  have hXs := (pointConvergesWithin_congr hext _).mp (hXc.comp_strictMono hns)
  obtain ⟨q, hqev, hq⟩ := (K.convergesIff_self zc s (fun k => X (some (ns k)))).mp hXs
  have hscal := hchart Y Z hlim (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) hZ'
    ((p.time : ℝ) - 1) M' hlt' hS' (id ∘ ns) hm K zc s hti q (fun k => X (some (ns k))) hqev
    hq
  -- the limit chart, lifted to `R`
  let c : R.flow.RegularChart := K.lim.liftTimeRestrictionOfLeftAccumulation
    (hJI := inter_subset_right) (thm1560_window_isOpen ((p.time : ℝ) - 1))
    (selbr_window_leftAcc hR)
  have hst : (s : ℝ) = (p.time : ℝ) := by
    have h1 := congrArg (fun w : (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1)
      none).flow.SpaceTime => (w.time : ℝ)) hzs
    have h2 := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hX0
    exact h1.trans h2
  have hsc : (p.time : ℝ) ∈ c.times := hst ▸ s.2
  have hs_eq : (⟨(p.time : ℝ), hsc⟩ : K.lim.times) = s := Subtype.ext hst.symm
  refine ⟨fun j => ns j + M', fun i j hij => Nat.add_lt_add_right (hns hij) M', c, hsc, zc,
    ?_, ?_⟩
  · change (R.flow.restrictSpaceTimeEquiv inter_subset_right
      (K.lim.toSpaceTime (zc, (⟨(p.time : ℝ), hsc⟩ : K.lim.times)))).val = p
    rw [hs_eq, hzs]
    exact hX0
  · change Tendsto _ atTop (𝓝 (metricScalarAt (K.lim.metric (p.time : ℝ)) zc))
    have hlim' : metricScalarAt (K.lim.metric (s : ℝ)) zc =
        metricScalarAt (K.lim.metric (p.time : ℝ)) zc := by rw [hst]
    rw [← hlim']
    refine hscal.congr fun n => ?_
    rw [← (hXk (ns n)).1, ← (hXk (ns n)).2]
    rfl

end RicciFlow.Bamler.Structure
