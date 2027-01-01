/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueCapture
import RicciFlow.Bamler.Structure.LimitRowGlueLocalCloseProof

/-! # The atlas-chart capture `L4a″` over a stage capture of the row worldlines

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202, `thm924`), proof
of Claim 9.24.1 (l.6232–6275), and `Thm_smooth_convergence` (Theorem 9.21(c), l.5430), in atlas
form.

`limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd` proves the frozen child `L4a″`
(`LimitRowRegularScaleWindowGlueChartStatement'`) over one child,
`LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'` (`L4a′-S⁺`): the stage capture
`L4a′-S` of `LimitRowRegularScaleWindowStageAssembly.lean` with, in addition, the limit point `w`
in the surviving neighbourhood `P°(z; ρ'/2, -(ρ'/2)², T*)`.

*Dependency on `L3`.* `w ∈ ℛ*` is needed (to put `w` in an atlas member). It comes from the
binder `P°(z; ρ'/2, -(ρ'/2)², T*) ⊆ ℛ*` together with `w ∈ P°(…)`; the latter needs
`-a < t₀ + T*`, which is the binder `-a - t₀ < T*` (the output of `L3`, consumed as a hypothesis
of the frozen statement). No proof here uses `L3`, so there is no cycle.

*Proof over the child.* Along the child's subsequence `ns`, `w ∈ ℛ*` lies below the top of the
window, so along a further subsequence `ns'` it is `K.lim(p, t)` for an atlas member `K` with `t`
interior to the chart times (`exists_atlas_point`). The child's convergence passes to `ns ∘ ns'`
(`pointConvergesWithin_reindex_comp`), and Theorem 9.21(c) (`K.converges_iff`) gives chart
coordinates `q k → (p, t)` of the stage points `yw (ns' k)`. The stage charts are static
(`LimitRow.windowRegularChart_slice_eq_of_mem`), so the row point `xs` is the time-`t` slice of
`toCarrier_k (q k).1`, and `lrglMap K k x` is the time-`t` slice of `toCarrier_k p`
(`lrglMap_eq`); their distance tends to `0` (`lrglc_spatial_proximity`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slice distance of a window row is the Riemannian distance of `shiftMetric`
(by definition; as `limitRow_window_slice_edist`). -/
private theorem lrgcp_slice_edist [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ)
    (a : ℝ) (k : ℕ) (c : (limitRowWindow Z φ R M a (some k)).flow.RegularChart) (t : ℝ)
    (ht : t ∈ c.times) (y z : c.Carrier) :
    edist (c.slice ⟨t, ht⟩ y) (c.slice ⟨t, ht⟩ z) =
      riemannianEDistOf ((Z (φ (k + M))).shiftMetric t)
        (show (Z (φ (k + M))).M from (c.slice ⟨t, ht⟩ y).val)
        (show (Z (φ (k + M))).M from (c.slice ⟨t, ht⟩ z).val) :=
  rfl

variable (E) in
/-- **Child `L4a′-S⁺` (stage capture of the row worldlines, in the surviving neighbourhood).**
The binders of `L4a″`; the conclusion of `L4a′-S`
(`LimitRowRegularScaleWindowStageRowCaptureStatement'`) together with
`w ∈ P°(z; ρ'/2, -(ρ'/2)², T*)`. True: the points `yw k` lie on the static worldlines of row points
within `ρ'/8` of `zs k` at time `t₀`; by the stage identification of Claim 9.24.1
(`lrws_exists_stageIdentification` at `σ₀ = -a - t₀ < T*`) their limit lies on the worldline,
at time `-a ∈ (t₀, t₀ + T*)`, of a point of the closed `g_{t₀}`-ball of radius `ρ'/8 < ρ'/2`
about `z`. -/
def LimitRowRegularScaleWindowStageRowCaptureNbhdStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, (Z (φ (σ n))).RegularScaleFloor' (s n) ρ (show (Z (φ (σ n))).M from
          (xs n).point.val)) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
      ∀ (a₀ : ℝ), a₀ < -a → ∀ (M : ℕ),
        (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
      ∀ (hS : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
          (bamlerHn (Module.finrank ℝ E))),
      ∀ (hIn : ∀ o, (lrwcP Z φ R σ M a₀ o).times.Nontrivial),
      ∀ (ρ' e t₀ : ℝ), 0 < ρ' → ρ' ^ 2 ≤ 1 → (Module.finrank ℝ E : ℝ) * ρ' ≤ e →
        a₀ + ρ' ^ 2 < t₀ → t₀ < -ρ' ^ 2 → t₀ < -a → -a - t₀ < (ρ' / 2) ^ 2 →
      ∀ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
        (z.time : ℝ) = t₀ →
        (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
          (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) →
        (∀ᶠ k in atTop, ENNReal.ofReal e <
          selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ)) →
        (∀ᶠ k in atTop, riemannianEDistOf
          ((Z (φ (σ (k + M)))).S.base.metric ((Z (φ (σ (k + M)))).T + t₀))
          (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
          (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) <
            ENNReal.ofReal (ρ' / 8)) →
      ∀ (h : z ∈ (lrwcP Z φ R σ M a₀ none).flow.regularPart) (Tstar : ℝ),
        Tstar ∈ Ioc 0 ((ρ' / 2) ^ 2) →
        Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2)
          ((ρ' / 2) ^ 2) Tstar ⊆ smoothSet (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
            hS.ordConnected_times hIn hS.regularPartsCompatible' →
        (lrwcRS hS hIn).IsOpenUnscathed ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) Tstar →
        (lrwcRS hS hIn).RmBoundedOn
          ((lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) Tstar)
          ((ρ' / 2) ^ 2)⁻¹ →
        -a - t₀ < Tstar →
        ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∃ (w : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
            (yw : ∀ k, (lrwcP Z φ R σ M a₀ (some (ns k))).flow.SpaceTime),
            (w.time : ℝ) = -a ∧
            (∀ k, (show (Z (φ (σ (ns k + M)))).M from Subtype.val (yw k).point) =
              (show (Z (φ (σ (ns k + M)))).M from (xs (ns k + M)).point.val)) ∧
            (∀ k, -s (ns k + M) ∈ (lrwcP Z φ R σ M a₀ (some (ns k))).times) ∧
            ((lrwcC Z φ R C σ M a₀).reindex (Option.map ns)).PointConvergesWithin
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w yw o).time)
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w yw
                o).point) (∅ ∩ Ioo a₀ 0) ∧
            w ∈ Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2)
              ((ρ' / 2) ^ 2) Tstar

/-- **`L4a″` over `L4a′-S⁺`** (see the module docstring). -/
theorem limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd
    (hcap : LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'.{u} E) :
    LimitRowRegularScaleWindowGlueChartStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn
    ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm hsurv
  obtain ⟨ns, hns, w, yw, hw, hval, hmem, hc, hwN⟩ := hcap Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs
    xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt
    hconv hrad hprox h Tstar hTs hsub hU hRm hsurv
  have hwS := hsub hwN
  have ha0 : -a < 0 := by linarith
  have hwtop : ∃ s' ∈ (Iic (0 : ℝ) ∩ Ioo a₀ 0), (w.time : ℝ) < s' :=
    ⟨-a / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hw]; linarith⟩
  obtain ⟨ns', hns', hatlas⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hns
  obtain ⟨K, p, t, hpt, hint⟩ := hatlas w hwS hwtop
  -- the child's convergence along `ns ∘ ns'`, then through `id`
  have hc' := pointConvergesWithin_reindex_comp (P := lrwcP Z φ R σ M a₀) hns' hc
  rw [← hpt] at hc'
  have hc'' := (pointConvergesWithin_reindex_map_map_iff (σ := ns ∘ ns') (κ := id)
    (P := lrwcP Z φ R σ M a₀) (C := lrwcC Z φ R C σ M a₀)
    (K.lim.toSpaceTime (p, t)) (fun k => yw (ns' k))).2 hc'
  obtain ⟨q, hq, hqt⟩ := (K.converges_iff id strictMono_id p t _).1 hc''
  -- the point of `R` behind `w`
  let x : R.flow.SpaceTime := ⟨⟨w.time, w.time.2.2⟩, w.point⟩
  have hsw : (x.time : ℝ) ∈ Ioo a₀ 0 := w.time.2.1.2
  have hpt' : K.lim.toSpaceTime (p, t) =
      limitRowWindowPoint Z (φ ∘ σ) R M a₀ x.time.2 hsw x.point := hpt
  have hx : x ∈ lrglChartDom K := ⟨hsw, (p, t), hpt'⟩
  have hxtt : (x.time : ℝ) = t := (congrArg (fun y => (y.time : ℝ)) hpt).symm
  have hlimt : K.lim.times ∈ 𝓝 (t : ℝ) := mem_interior_iff_mem_nhds.1 hint
  obtain ⟨l, u', ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hlimt
  have hq1 : Tendsto (fun k => (q k).1) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hqt
  have hq2 : Tendsto (fun k => (q k).2) atTop (𝓝 (t : ℝ)) :=
    (continuous_snd.tendsto _).comp hqt
  refine ⟨ns ∘ ns', hns.comp hns', fun k => ?_, K, x, hx, hxtt.trans ?_, fun ε hε => ?_⟩
  · have h := hmem (ns' k)
    exact ⟨h.2.1, h.1.2.2⟩
  · rw [← hxtt]
    exact hw
  have hprox' := lrglc_spatial_proximity K hint p hq1 (tendsto_const_nhds (x := (t : ℝ))) hε
  filter_upwards [hq, hprox', K.eventually_embedding, hq2.eventually (Ioo_mem_nhds hl hu)] with
    k hk hpk hemb hIoo
  obtain ⟨hkt, -, hkeq⟩ := hk
  have htk : (t : ℝ) ∈ (K.chart k).times := hemb.1 t.2
  have hmap := lrglMap_eq K k hx (p, t) hpt' htk
  have hO : Ioo l u' ⊆ (K.chart k).times := hlu.trans hemb.1
  have hst := LimitRow.windowRegularChart_slice_eq_of_mem (Z (φ (σ (ns (ns' k) + M)))) a₀
    (hlt (ns (ns' k))) (K.chart k) (hS.hConcentrated (some (ns (ns' k)))) isOpen_Ioo
    ordConnected_Ioo hO (K.toCarrier k (q k).1) hIoo ⟨hl, hu⟩
  have hy : (show (Z (φ (σ (ns (ns' k) + M)))).M from Subtype.val (yw (ns' k)).point) =
      (show (Z (φ (σ (ns (ns' k) + M)))).M from
        ((K.chart k).slice ⟨(q k).2, hkt⟩ (K.toCarrier k (q k).1)).val) := by
    rw [← hkeq]
    rfl
  have hxs := (hval (ns' k)).symm.trans (hy.trans hst)
  have hd : riemannianEDistOf ((Z (φ (σ (ns (ns' k) + M)))).S.base.metric
      ((Z (φ (σ (ns (ns' k) + M)))).T + t))
      (show (Z (φ (σ (ns (ns' k) + M)))).M from
        ((K.chart k).slice ⟨t, htk⟩ (K.toCarrier k (q k).1)).val)
      (show (Z (φ (σ (ns (ns' k) + M)))).M from
        ((K.chart k).slice ⟨t, htk⟩ (K.toCarrier k p)).val) < ENNReal.ofReal ε := by
    have h1 := hpk htk
    rw [lrgcp_slice_edist Z (φ ∘ σ) R M a₀ (ns (ns' k)) (K.chart k) t htk,
      LimitRow.shiftMetric_apply, DifferentialGeometry.riemannianEDistOf_comm] at h1
    exact h1
  rw [hmap, hxtt]
  change riemannianEDistOf _ (show (Z (φ (σ (ns (ns' k) + M)))).M from
    (xs (ns (ns' k) + M)).point.val) _ < _
  rw [hxs]
  exact hd

end RicciFlow.Bamler.Structure
