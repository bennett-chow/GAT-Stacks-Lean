/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRadiusW1PointCaptureProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowGlueChartProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureRows
import RicciFlow.Bamler.Structure.LimitRowWindowStageRowBall
import RicciFlow.Bamler.Structure.ParabolicStageBallCapture
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof

/-! # `L34-W` split into the survival `L3-W` and the floor-free chart capture `L4a″-W`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7262–7286 and l.5515–5519; Bamler II,
arXiv:2008.09298v2, `Thm_conv_parab_nbhd` (Theorem 9.58, `thm924`), proof of Claim 9.24.1.

`limitRowRadiusW1WindowSurvivalChart'_of_children` proves `L34-W`
(`LimitRowRadiusW1WindowSurvivalChartStatement'`, `LimitRowRadiusW1PointCaptureProof.lean`) from

* `LimitRowRadiusW1WindowSurvivalStatement'` (`L3-W`, open): the binders of `L34-W` through its
  clause-(b) premise, conclusion `-a - t₀ < T*`;
* `LimitRowRadiusW1WindowGlueChartStatement'` (`L4a″-W`): the binders of `L34-W` with the
  clause-(b) premise replaced by `-a - t₀ < T*`; proved here (`limitRowRadiusW1WindowGlueChart'`).

The proof of `L4a″-W` is the floor-free port of `L4a″`
(`limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd` over
`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children`, with the proved leaves
`limitRowWindowRowsThm924'`, `limitRowWindowStageRowBall`, `parabolicStageBallCapture`,
`parabolicStageChartEDist`): those proofs never use the floor `RegularScaleFloor'` binder nor `ρ`,
and none of the leaves has a floor binder. The `W₁` binders of `L34-W` are not used either.

`LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement` (`L3-W-V`) is stated for the next
job: no early death for the pole density `v^∞ = limitRowStarDensity`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equal window points have equal manifold points (as `lrsrc_point_congr`). -/
private theorem lrwsc_point_congr [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {M : ℕ} {a₀ : ℝ} {k : ℕ} {w₁ w₂ : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime}
    (h : w₁ = w₂) :
    (show (Z (φ (σ (k + M)))).M from w₁.point.val) =
      (show (Z (φ (σ (k + M)))).M from w₂.point.val) := by
  subst h
  rfl

/-- The slice distance of a window row is the Riemannian distance of `shiftMetric`
(as `lrgcp_slice_edist`). -/
private theorem lrwsc_slice_edist [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ)
    (a : ℝ) (k : ℕ) (c : (limitRowWindow Z φ R M a (some k)).flow.RegularChart) (t : ℝ)
    (ht : t ∈ c.times) (y z : c.Carrier) :
    edist (c.slice ⟨t, ht⟩ y) (c.slice ⟨t, ht⟩ z) =
      riemannianEDistOf ((Z (φ (k + M))).shiftMetric t)
        (show (Z (φ (k + M))).M from (c.slice ⟨t, ht⟩ y).val)
        (show (Z (φ (k + M))).M from (c.slice ⟨t, ht⟩ z).val) :=
  rfl

/-- **`L4a′-S⁺` without the floor.** `LimitRowRegularScaleWindowStageRowCaptureNbhdStatement'`
with the binders `ρ`, `0 < ρ` and `RegularScaleFloor'` removed; the proof of
`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children` verbatim (it never uses them), over
the proved leaves. -/
private theorem lrwsc_stageRowCaptureNbhd :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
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
              ((ρ' / 2) ^ 2) Tstar := by
  intro _ Y Z hlim φ R C hZ a ha σ hσ s hs xs hxt ha' μ hvar hμ a₀ ha₀ M hlt hS hIn
    ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm hsurv
  have hR : LimitRowWindowRowsThm924Statement'.{u} E := limitRowWindowRowsThm924'
  have hT : LimitRowWindowStageRowBallStatement'.{u} E := limitRowWindowStageRowBall
  have hG : ParabolicStageBallCaptureStatement.{u} := parabolicStageBallCapture
  have hE : ParabolicStageChartEDistStatement.{u} := parabolicStageChartEDist
  -- the rows hypotheses at `zs k`, scale `ρ'/2`
  obtain ⟨α, hα, hP⟩ := hR hlim (isLimitRowSlabLimit_subseq hZ hσ) hS hIn (extend z zs) hconv
    hρ' hρ1 hne (by change a₀ + ρ' ^ 2 < (z.time : ℝ); rw [hzt]; exact hlo)
    (by change (z.time : ℝ) < -ρ' ^ 2; rw [hzt]; exact hhi) hrad
  -- the constants: `σ₀ = -a - t₀ < b₁ < T*`, the stage window `(-T₁, b₁)`, radius `r₁ = 3ρ'/8`
  have hρsq : 0 < ρ' ^ 2 := by positivity
  have h4 : (ρ' / 2) ^ 2 = ρ' ^ 2 / 4 := by ring
  have hTpos : 0 < Tstar := hTs.1
  have hTle : Tstar ≤ ρ' ^ 2 / 4 := h4 ▸ hTs.2
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ, σ₀ = -a - t₀ := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = (σ₀ + Tstar) / 2 := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, T₁ = ρ' ^ 2 / 8 := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 3 * ρ' / 8 := ⟨_, rfl⟩
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀]; linarith
  have hσ₀T : σ₀ < Tstar := by rw [hσ₀]; exact hsurv
  have hσb : σ₀ < b₁ := by rw [hb₁]; linarith
  have hbT : b₁ < Tstar := by rw [hb₁]; linarith
  have hT₁0 : 0 < T₁ := by rw [hT₁]; positivity
  have hr₁0 : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁D : r₁ < ρ' / 2 := by rw [hr₁]; linarith
  -- the stage of the rows on `(-T₁, b₁)` with capture radius `r₁`
  obtain ⟨St⟩ := exists_parabolicStage (a := -T₁) (b := b₁) (r := r₁) hS hS.ordConnected_times
    hIn hS.regularPartsCompatible' z zs hconv (half_pos hρ') hα hP (by linarith) (by linarith)
    (by linarith) (by linarith)
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    ⟨t₀ + Tstar, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    hr₁0 hr₁D
  -- Claim 9.24.1 (a), (b) on the stage at `D₁ = r₁`, `T₁⁻ = T₁`, `T₁⁺ = b₁`
  have hinc : Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ r₁ T₁ b₁ ⊆
      Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) Tstar :=
    image_mono ((RicciFlowSpacetime.openParabolicNbhd_mono_right _ _ hbT.le).trans
      (RicciFlowSpacetime.openParabolicNbhd_mono hr₁D.le (by linarith)))
  have hU₁ : (lrwcRS hS hIn).IsOpenUnscathed ⟨z, h⟩ r₁ T₁ b₁ :=
    (hU.mono_right hbT.le).mono hr₁D.le (by linarith)
  obtain ⟨κ, hκ, X, -, -, himage, -, hb9, -⟩ := ParabolicStage.claim9241_ab hS hconv St
    strictMono_id h hr₁0 hT₁0 (by linarith) le_rfl le_rfl le_rfl
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    ⟨t₀ + Tstar, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    hU₁ (hinc.trans hsub)
  -- the row points at the base times, and their stage points
  obtain ⟨v, hv⟩ := hT Y Z φ R C σ xs a₀ M hlt hS hIn ρ' e t₀ hρ' hne hlo hhi z zs hzt hconv
    hrad hprox
  have hsubT : Tendsto St.sub atTop atTop := St.strictMono_sub.tendsto_atTop
  obtain ⟨q, hq⟩ := hG St (by linarith) (by linarith) (ρ'' := ρ' / 4) (r' := 5 * ρ' / 16)
    (by positivity) (by linarith) (by rw [hr₁]; linarith) (fun k => v (St.sub k))
    ((hsubT.eventually hv).mono fun k hk => hk.1)
  -- the row times lie in the window eventually
  have hsev : ∀ᶠ n in atTop, s (n + M) ∈ Ioo 0 (-a₀) :=
    (tendsto_add_atTop_nat M).eventually (hs (Ioo_mem_nhds ha (by linarith)))
  have hιT : Tendsto (fun j => St.sub (κ j)) atTop atTop :=
    hsubT.comp hκ.tendsto_atTop
  have hall := (hκ.tendsto_atTop.eventually hq).and (hιT.eventually (hv.and hsev))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  -- a convergent subsequence of the stage points
  have : TopologicalSpace.MetrizableSpace St.Q := Manifold.metrizableSpace (𝓡 St.dim) St.Q
  have hK : IsCompact (closure (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩
      (5 * ρ' / 16))) := (St.ball _ (by rw [hr₁]; linarith)).1
  obtain ⟨y, -, ν, hν, hlimq⟩ := hK.tendsto_subseq (x := fun j => q (κ (j + N)))
    fun j => subset_closure (hN (j + N) (by omega)).1.1
  have hμ : StrictMono fun i => ν i + N := fun i j hij => Nat.add_lt_add_right (hν hij) N
  have hlimq' : Tendsto (fun i => q (κ (ν i + N))) atTop (𝓝 y) := hlimq
  -- `y ∈ B_{g′_0}(x′, r₁)`
  have hyball : y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ := by
    obtain ⟨i, hi⟩ := (hlimq'.eventually (eventually_riemannianEDistOf_lt (St.limit 0) y
      (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ρ' / 16)))).exists
    have hqi := (hN (ν i + N) (by omega)).1.1
    change riemannianEDistOf _ _ _ < _
    calc _ ≤ _ := riemannianEDistOf_triangle (St.limit 0) ⟨St.center, St.center_mem⟩
          (q (κ (ν i + N))) y
      _ < ENNReal.ofReal (5 * ρ' / 16) + ENNReal.ofReal (ρ' / 16) := by
          rw [riemannianEDistOf_comm (St.limit 0) (q (κ (ν i + N))) y]
          exact ENNReal.add_lt_add hqi hi
      _ = ENNReal.ofReal r₁ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hr₁]
          congr 1
          ring
  -- Claim 9.24.1(b) at `(σ₀, y)` moved to the stage points of the row points
  have hσI : σ₀ ∈ Icc (-T₁) b₁ := ⟨by linarith, hσb.le⟩
  have hp : ((σ₀, y) : ℝ × St.domain) ∈ Ioo (-T₁) b₁ ×ˢ
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ :=
    ⟨⟨by linarith, hσb⟩, hyball⟩
  have hc2 := lrsrc_stage_pointConvergesWithin St hσI (κ := id ∘ κ) hμ (X (σ₀, y)) y
    (fun i => q (κ (ν i + N))) (hb9 (σ₀, y) hp)
    (hE St hσI (hκ.comp hμ) (fun i => q (κ (ν i + N))) y hlimq')
  let ns : ℕ → ℕ := (St.sub ∘ id ∘ κ) ∘ fun i => ν i + N
  let yw : ∀ i, (lrwcP Z φ R σ M a₀ (some (ns i))).flow.SpaceTime := fun i =>
    (St.chart (κ (ν i + N))).toSpaceTime (St.toCarrier (κ (ν i + N)) (q (κ (ν i + N))),
      ⟨_, St.times_mem (κ (ν i + N)) σ₀ hσI⟩)
  have hnsT : Tendsto ns atTop atTop :=
    (((St.strictMono_sub.comp strictMono_id).comp hκ).comp hμ).tendsto_atTop
  refine ⟨ns, ((St.strictMono_sub.comp strictMono_id).comp hκ).comp hμ, X (σ₀, y), yw, ?_,
    fun i => ?_, fun i => ?_, hc2,
    hinc (himage.subset (mem_image_of_mem X hp))⟩
  · -- the time of the limit point: `t(zs (ns i)) + σ₀ → t₀ + σ₀ = -a`
    have h1 : Tendsto (fun i => ((zs (ns i)).time : ℝ) + σ₀) atTop (𝓝 (t₀ + σ₀)) := by
      have h0 : Tendsto (fun k => ((zs k).time : ℝ)) atTop (𝓝 t₀) := hzt ▸ hconv.1
      exact (h0.comp hnsT).add_const σ₀
    have h2 := hc2.1
    exact (tendsto_nhds_unique h2 h1).trans (by rw [hσ₀]; ring)
  · -- the stage charts are static
    obtain ⟨⟨-, hh, heq⟩, ⟨-, hpt⟩, -⟩ := hN (ν i + N) (by omega)
    set k := κ (ν i + N) with hk
    have hO : Ioo (((zs (St.sub k)).time : ℝ) + -T₁) (((zs (St.sub k)).time : ℝ) + b₁) ⊆
        (St.chart k).times := fun t ht => by
      have h' := St.times_mem k (t - ((zs (St.sub k)).time : ℝ))
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [add_sub_cancel] at h'
    have hst := LimitRow.windowRegularChart_slice_eq_of_mem (Z (φ (σ (ns i + M)))) a₀
      (hlt (ns i)) (St.chart k) (hS.hConcentrated (some (ns i))) isOpen_Ioo ordConnected_Ioo hO
      (St.toCarrier k (q k)) (t₁ := ((zs (St.sub k)).time : ℝ) + σ₀)
      (t₂ := ((zs (St.sub k)).time : ℝ)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    exact hst.trans ((lrwsc_point_congr heq).trans hpt)
  · -- the row times lie in the window
    have hsi : s (ns i + M) ∈ Ioo 0 (-a₀) := (hN (ν i + N) (by omega)).2.2
    have hti := (xs (ns i + M)).time.2
    rw [hxt] at hti
    exact ⟨⟨⟨by linarith [hlt (ns i), hsi.2], by linarith [hsi.1]⟩, by linarith [hsi.2],
      by linarith [hsi.1]⟩, hti⟩

attribute [local instance] borelOf

variable (E) in
/-- **Child `L3-W` (survival past `-a`, `W₁` form).** The binders of `L34-W`
(`LimitRowRadiusW1WindowSurvivalChartStatement'`) through its clause-(b) premise; conclusion
`-a - t₀ < T*`. Same shape as `L3` (`LimitRowRegularScaleWindowSurvivalStatement'`) with (K′)'s
binders in place of the floor and with `hsub`, `hU`, `hRm` kept.

*Why true.* Otherwise `T* ≤ -a - t₀ < (ρ'/2)²`, the guard of clause (b) holds (`s' = -a/2`), and
clause (b) at `D' = ρ'/4` gives `v^∞ → 0` on `B(z, ρ'/4)` as `t ↗ t₀ + T* ≤ -a < 0`. Transport to
`R` (`lrwcP … none` is `R` restricted to `(a₀, 0)`; `isRegularPoint_restrict_iff`,
`survivesTo_restrictRegularPart_iff`, `limitRowWindowLimitDensity`) and `L3-W-V`
(`LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement`) at `y = z`, `T = t₀ + T*`. -/
def LimitRowRadiusW1WindowSurvivalStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ (r D₁ : ℝ), 0 < r →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, ENNReal.ofReal r ≤ curvatureRadius (Z (φ (σ n))).S
          (show (Z (φ (σ n))).M from (xs n).point.val) ((Z (φ (σ n))).T - s n)) →
        (∀ n, ∫⁻ w, riemannianEDistOf ((Z (φ (σ n))).S.base.metric ((Z (φ (σ n))).T - s n))
            (show (Z (φ (σ n))).M from (xs n).point.val) w
            ∂conjugateKernelMeasure (Z (φ (σ n))).S.base.metric (Z (φ (σ n))).K
              (Z (φ (σ n))).T (Z (φ (σ n))).p ((Z (φ (σ n))).T - s n) ≤ ENNReal.ofReal D₁) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure
            (μ.probability t).toMeasure ≤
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
        (Tstar < (ρ' / 2) ^ 2 →
          (∃ s' ∈ Iic (0 : ℝ) ∩ Ioo a₀ 0, (z.time : ℝ) + Tstar < s') →
          ∀ D' < ρ' / 2, ∀ vInf : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime → ℝ,
            IsChartDensityBefore (lrwcP Z φ R σ M a₀ none).flow ((z.time : ℝ) + Tstar)
              ((lrwcP Z φ R σ M a₀ none).conjugate.restrict
                (lrwcP Z φ R σ M a₀ none).flow inter_subset_left) vInf →
            (lrwcRS hS hIn).SupTendstoZero
              ((lrwcRS hS hIn).sliceBall ⟨z, h⟩ D')
              ((z.time : ℝ) + Tstar) (fun w => vInf w.1)) →
        -a - t₀ < Tstar

variable (E) in
/-- **Child `L4a″-W` (atlas-chart capture of the row points, `W₁` form).** The binders of `L34-W`
with its clause-(b) premise replaced by `-a - t₀ < T*` (the output of `L3-W`), conclusion of
`L34-W`. This is `L4a″` (`LimitRowRegularScaleWindowGlueChartStatement'`) with (K′)'s binders in
place of the floor; proved below (`limitRowRadiusW1WindowGlueChart'`). -/
def LimitRowRadiusW1WindowGlueChartStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ (r D₁ : ℝ), 0 < r →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, ENNReal.ofReal r ≤ curvatureRadius (Z (φ (σ n))).S
          (show (Z (φ (σ n))).M from (xs n).point.val) ((Z (φ (σ n))).T - s n)) →
        (∀ n, ∫⁻ w, riemannianEDistOf ((Z (φ (σ n))).S.base.metric ((Z (φ (σ n))).T - s n))
            (show (Z (φ (σ n))).M from (xs n).point.val) w
            ∂conjugateKernelMeasure (Z (φ (σ n))).S.base.metric (Z (φ (σ n))).K
              (Z (φ (σ n))).T (Z (φ (σ n))).p ((Z (φ (σ n))).T - s n) ≤ ENNReal.ofReal D₁) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure
            (μ.probability t).toMeasure ≤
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
        ∃ τ : ℕ → ℕ, StrictMono τ ∧
          (∀ k, -s (τ k + M) ∈ Ico (Z (φ (σ (τ k + M)))).shiftStart 0) ∧
          ∃ K : ConvergenceChart (fun o => limitRowWindow Z (φ ∘ σ) R M a₀ (o.map τ))
            ((lrwcC Z φ R C σ M a₀).reindex (Option.map τ)) (∅ ∩ Ioo a₀ 0),
          ∃ x ∈ lrglChartDom K, (x.time : ℝ) = -a ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
              riemannianEDistOf (I := 𝓘(ℝ, E))
                ((Z (φ (σ (τ k + M)))).S.base.metric ((Z (φ (σ (τ k + M)))).T + x.time))
                (show (Z (φ (σ (τ k + M)))).M from (xs (τ k + M)).point.val)
                (lrglMap K k x) < ENNReal.ofReal ε


/-- **`L4a″-W`, proved**: the floor-free port of
`limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd` over `lrwsc_stageRowCaptureNbhd`. -/
theorem limitRowRadiusW1WindowGlueChart' : LimitRowRadiusW1WindowGlueChartStatement'.{u} E := by
  intro _ Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ a₀ ha₀ M hlt
    hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm
    hsurv
  obtain ⟨ns, hns, w, yw, hw, hval, hmem, hc, hwN⟩ := lrwsc_stageRowCaptureNbhd Y Z hlim φ R C
    hZ a ha σ hσ s hs xs hxt ha' μ hvar hμ a₀ ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀
    hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm hsurv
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
    rw [lrwsc_slice_edist Z (φ ∘ σ) R M a₀ (ns (ns' k)) (K.chart k) t htk,
      LimitRow.shiftMetric_apply, DifferentialGeometry.riemannianEDistOf_comm] at h1
    exact h1
  rw [hmap, hxtt]
  change riemannianEDistOf _ (show (Z (φ (σ (ns (ns' k) + M)))).M from
    (xs (ns (ns' k) + M)).point.val) _ < _
  rw [hxs]
  exact hd

/-- **`L34-W` over `L3-W` and `L4a″-W`.** -/
theorem limitRowRadiusW1WindowSurvivalChart'_of_children
    (h3 : LimitRowRadiusW1WindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRadiusW1WindowGlueChartStatement'.{u} E) :
    LimitRowRadiusW1WindowSurvivalChartStatement'.{u} E := by
  intro _ Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ a₀ ha₀ M hlt
    hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm
    hb
  exact h4 Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ a₀ ha₀ M hlt
    hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm
    (h3 Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ a₀ ha₀ M hlt
      hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU
      hRm hb)

/-- **`L34-W` over `L3-W`** (`L4a″-W` proved). -/
theorem limitRowRadiusW1WindowSurvivalChart'_of_survival
    (h3 : LimitRowRadiusW1WindowSurvivalStatement'.{u} E) :
    LimitRowRadiusW1WindowSurvivalChartStatement'.{u} E :=
  limitRowRadiusW1WindowSurvivalChart'_of_children h3 limitRowRadiusW1WindowGlueChart'

variable (E) in
/-- **Child `L3-W-V` (no early death for the pole density).** Along an `𝔽`-limit of almost-static,
almost-selfsimilar limit rows, a worldline `y` of `ℛ` surviving on `[t(y), T)`, `T < 0`, cannot
have `v^∞(y(s)) → 0` as `s ↗ T`, where `v^∞ = limitRowStarDensity` is the density of the pole
flow `ν^∞` (not the kernel `K`, as in `limitRowsAlmostStaticSelfsimilar_noEarlyDeath`).

*Why true* (J149). `v^∞(w) ≥ ∫_U v^∞ K(·; w) dg` (reproduction of `ν^∞`), `v^∞ ≥ c > 0` on an open
`U` of later regular points (`limitRowStarDensity_pos_of_mem_regularPart`); translate in time
with `thm1560KernelTranslation` (`Ric = 0`, so volume is preserved along worldlines); Fatou gives
`K(x′; y(T − b)) = 0` for some `x′`, contradicting positivity of the kernel. Est. 250–400 lines. -/
def LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → LimitRowsAlmostStaticSelfsimilar Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R C) (hI : R.times.OrdConnected)
      (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
      (y : R.flow.regularPart) (T : ℝ), ((y : R.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((y : R.flow.SpaceTime).time : ℝ) T ⊆
        (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes y →
      ¬ (thm1560Spacetime R.flow hI hIn hcompat).SupTendstoZero {y} T
          (fun w => limitRowStarDensity R hZ.2.1 (w : R.flow.SpaceTime))

end RicciFlow.Bamler.Structure
