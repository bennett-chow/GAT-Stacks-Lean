/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRadiusW1PointKernelPrimeProof

/-! # (K′-C), the capture of the row points, over two window children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7262–7286, `Lem_tdrrm` (a), (e), (f), (g)
(l.4745–4761) and the death exclusion of l.5515–5519; Bamler II, arXiv:2008.09298v2,
`Thm_conv_parab_nbhd` (Theorem 9.58, `thm924`) and Theorem 9.21(c) (`limitRowGlueLocalTendsto`).

`limitRowRadiusW1PointCapture'_of_children` proves `LimitRowRadiusW1PointCaptureStatement'`
(K′-C) by the window route of `limitRowRegularScaleFullCapture'_of_children`
(`LimitRowRegularScaleWindowGlueCapture.lean`), with the floor `RegularScaleFloor'` (`r_Rm ≥ ρ`
and `f ≤ ρ⁻¹`) replaced by (K′)'s binders: the radius floor `r_Rm ≥ r`, the `W₁` bound `D₁` and
the row hypothesis `LimitRowsAlmostStaticSelfsimilar Z`. `L2` (`selbr_window_rows_thm924`),
Theorem 9.24 (`thm924`), Theorem 9.21(c) (`limitRowGlueLocalTendsto`) and the transport
`lrgc_transport` are reused unchanged. Two children:

* `LimitRowRadiusW1WindowBaseStatement'` (`L1-W`): `L1` =
  `LimitRowRegularScaleWindowBaseStatement'` with (K′)'s binders;
* `LimitRowRadiusW1WindowSurvivalChartStatement'` (`L34-W`): `L4a″` =
  `LimitRowRegularScaleWindowGlueChartStatement'` with (K′)'s binders and with its input
  `-a - t₀ < T*` (the output of `L3` = `LimitRowRegularScaleWindowSurvivalStatement'`) replaced by
  `L3`'s own hypothesis, clause (b) of Theorem 9.24 at `z`.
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
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child `L1-W` (base point, `W₁` form).** `LimitRowRegularScaleWindowBaseStatement'`
(`LimitRowRegularScaleWindowCaptureAssembly.lean:65`) with the floor `RegularScaleFloor' (s n) ρ`
replaced by (K′)'s binders: `r_Rm ≥ r` at `(xs n, T - s n)`, the `W₁` bound `D₁` to the pole
kernel, and `LimitRowsAlmostStaticSelfsimilar Z`.

*Why true.* The proof of `L1` (`limitRowRegularScaleWindowBase'_of_pstarCapture`,
`LimitRowRegularScaleWindowBaseProof.lean:104`) uses the floor only through its radius part
`(hxf _).1` (directly and inside `limitRowWindowPStarDistance_of_regularScaleFloor'`, which reads
`hfloor.1`), and its child, the `P*` capture `limitRowWindowBasePStarCapture`
(`LimitRowWindowBasePStarCapture.lean`), never uses the floor binder. With `ρ := r` the radius
part is exactly the binder `r_Rm ≥ r` here; the `W₁` bound and the row hypothesis are not needed.
Port: the two proofs with the floor binder replaced (est. 300 lines, mostly verbatim). -/
def LimitRowRadiusW1WindowBaseStatement' : Prop :=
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
      ∀ (_ : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
          (bamlerHn (Module.finrank ℝ E))),
      ∃ ρ' e t₀ : ℝ, 0 < ρ' ∧ ρ' ^ 2 ≤ 1 ∧ (Module.finrank ℝ E : ℝ) * ρ' ≤ e ∧
        a₀ + ρ' ^ 2 < t₀ ∧ t₀ < -ρ' ^ 2 ∧ t₀ < -a ∧ -a - t₀ < (ρ' / 2) ^ 2 ∧
      ∃ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
        (z.time : ℝ) = t₀ ∧
        (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
          (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) ∧
        (∀ᶠ k in atTop, ENNReal.ofReal e <
          selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ)) ∧
        (∀ᶠ k in atTop, riemannianEDistOf
          ((Z (φ (σ (k + M)))).S.base.metric ((Z (φ (σ (k + M)))).T + t₀))
          (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
          (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) <
            ENNReal.ofReal (ρ' / 8))

variable (E) in
/-- **Child `L34-W` (survival past `-a` and atlas-chart capture, `W₁` form).**
`LimitRowRegularScaleWindowGlueChartStatement'` (`L4a″`,
`LimitRowRegularScaleWindowGlueCapture.lean:210`) with (K′)'s binders in place of the floor, and
with its last hypothesis `-a - t₀ < T*` replaced by the hypothesis of `L3`
(`LimitRowRegularScaleWindowSurvivalStatement'`,
`LimitRowRegularScaleWindowCaptureAssembly.lean:115`): clause (b) of Theorem 9.24 at `z` for
every chart density `v^∞` of the window limit pole flow.

*Why true.* First `-a - t₀ < T*` (`L3-W`): otherwise `T* ≤ -a - t₀ < (ρ'/2)²`, and clause (b)
gives whole-ball death of the worldlines of `B(z, D')` at `t₀ + T* ≤ -a < 0` with vanishing
kernels (`Lem_tdrrm`(g), l.4757–4761); over almost-static, almost-selfsimilar rows this is
excluded (l.5515–5519) by `limitRowsAlmostStaticSelfsimilar_noEarlyDeath`
(`LimitRowRadiusW1PointKernelPrimeProof.lean:97`: `Ric = 0` and time-translation invariance of
the limit heat kernel), read on the window through the regular part of the window limit. This
replaces `L3`'s use of the potential floor (its child `L3-D`, a density lower bound from
`f ≤ ρ⁻¹`). Then `L4a″`'s proof (`limitRowRegularScaleWindowGlueChart'_of_stageRowCaptureNbhd`
over `limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children`) applies verbatim: it never
uses the floor binder (it is only passed between these statements).
Split for the next job: `L3-W` (the death exclusion, est. 150–250) and the floor-free port of
`L4a″` (est. 250, verbatim). -/
def LimitRowRadiusW1WindowSurvivalChartStatement' : Prop :=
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

/-- **(K′-C) over `L1-W` and `L34-W`** (the window route of
`limitRowRegularScaleFullCapture'_of_children`, with `L2 = selbr_window_rows_thm924`,
Theorem 9.24 and `limitRowGlueLocalTendsto`). -/
theorem limitRowRadiusW1PointCapture'_of_children
    (h1 : LimitRowRadiusW1WindowBaseStatement'.{u} E)
    (h34 : LimitRowRadiusW1WindowSurvivalChartStatement'.{u} E) :
    LimitRowRadiusW1PointCaptureStatement'.{u} E := by
  intro _ Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ
  have hZ' := isLimitRowSlabLimit_subseq hZ hσ
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' (-a - 1)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have ha₀ : -a - 1 < -a := by linarith
  -- `L1-W`: the base point
  obtain ⟨ρ', e, t₀, hρ', hρ1, hne, hlo, hhi, ht₀, hgap, z, zs, hzt, hconv, hrad, hprox⟩ :=
    h1 Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s hs xs hxt hxr hxW ha' μ hvar hμ (-a - 1) ha₀
      M hlt hS
  have hIn : ∀ o, (lrwcP Z φ R σ M (-a - 1) o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (extend z zs o).time.2⟩
  -- `L2`: the row hypotheses of Theorem 9.24
  obtain ⟨α, hα, hP⟩ := selbr_window_rows_thm924 hlim hZ' hS hIn (extend z zs) hconv hρ' hρ1
    hne (by change -a - 1 + ρ' ^ 2 < (z.time : ℝ); rw [hzt]; exact hlo)
    (by change (z.time : ℝ) < -ρ' ^ 2; rw [hzt]; exact hhi) hrad
  -- Theorem 9.24 at `z`
  have htop : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo (-a - 1) 0, (z.time : ℝ) < s' :=
    ⟨t₀ / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
  obtain ⟨-, h, Tstar, hTs, hsub, hU, hRm, hab⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' z zs hconv htop (ρ' / 2) ((ρ' / 2) ^ 2) ((ρ' / 2) ^ 2)
    ((ρ' / 2) ^ 2)⁻¹ α (by positivity) (by positivity) (by positivity) hα hP
  -- `L34-W`: survival past `-a` and the chart capture
  obtain ⟨τ, hτ, hsI, K, x, hx, hxt', hprox'⟩ := h34 Y Z hlim hA φ R C hZ a ha r D₁ hr σ hσ s
    hs xs hxt hxr hxW ha' μ hvar hμ (-a - 1) ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀
    hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm
    fun hlt' hg D' hD' vInf hv => ((hab hlt' hg).2 D' hD').2.1 vInf hv
  have hmono : StrictMono fun k => τ k + M := fun i j h => Nat.add_lt_add_right (hτ h) M
  have hs' : Tendsto (fun k => -s (τ k + M)) atTop (𝓝 (x.time : ℝ)) := by
    rw [hxt']
    exact (hs.comp hmono.tendsto_atTop).neg
  -- Theorem 9.21(c) for `K` at varying times (`limitRowGlueLocalTendsto`)
  obtain ⟨xs₁, hxs₁, hc⟩ := limitRowGlueLocalTendsto (E := E) Y Z hlim (φ ∘ σ) R
    (thm1528SubseqCorrespondence Z φ R C σ) hZ' (-a - 1) M hlt hS τ hτ K x hx
    (fun k => -s (τ k + M)) hs' hsI (fun k => (xs (τ k + M)).point.val) hprox'
  -- transport from `(φ ∘ σ, C_σ)` back to `(φ, C)`
  have hc' := lrgc_transport (J := ∅) C (Option.map σ) (Option.map fun k => τ k + M)
    (Option.map (σ ∘ fun k => τ k + M)) (funext fun o => by cases o <;> rfl)
    (thm1528_subseq_domains_eq Z φ σ) (thm1528_subseq_family_heq Z φ σ R)
    (thm1528SubseqCorrespondence_heq Z φ R C σ)
    (X₁ := extend (P := fun o => limitRowFamily Z (φ ∘ σ) R (o.map fun k => τ k + M)) x xs₁)
    (X := extend (P := fun o => limitRowFamily Z φ R (o.map (σ ∘ fun k => τ k + M))) x xs₁)
    (Function.hfunext rfl fun o o' h => by
      obtain rfl := eq_of_heq h
      cases o <;> rfl) hc
  exact ⟨fun k => τ k + M, hmono, x, hxt', xs₁, hxs₁, hc'⟩

/-- **(K′) over `L1-W` and `L34-W`.** -/
theorem limitRowRadiusW1PointKernel'_of_windowChildren
    (h1 : LimitRowRadiusW1WindowBaseStatement'.{u} E)
    (h34 : LimitRowRadiusW1WindowSurvivalChartStatement'.{u} E) :
    LimitRowRadiusW1PointKernelStatement'.{u} E :=
  limitRowRadiusW1PointKernel'_of_capture (limitRowRadiusW1PointCapture'_of_children h1 h34)

end RicciFlow.Bamler.Structure
