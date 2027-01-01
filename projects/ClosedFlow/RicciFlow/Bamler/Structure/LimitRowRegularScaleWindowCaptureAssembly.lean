/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowCaptureProof
import RicciFlow.Bamler.Structure.Thm1528WindowNeighbourhoodProof

/-! # The chart capture on a window over its children `L1`–`L4a`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202, `thm924`) and
`Thm_smooth_convergence`; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7248–7285.

`limitRowRegularScaleWindowChart'_of_children` proves `LimitRowRegularScaleWindowChartStatement'
E` (`LimitRowRegularScaleWindowCaptureProof.lean`) on the window `(-a - 1, 0)` of a tail of
`φ ∘ σ` (`IsLimitRowSlabLimit.exists_setting_restrict`) from three children:

* `L1` `LimitRowRegularScaleWindowBaseStatement'` — a base point `z` at `t₀ < -a` with
  approximants `zs k` close to the worldlines of the row points and with a radius floor;
* `L3` `LimitRowRegularScaleWindowSurvivalStatement'` — the unscathed time of Theorem 9.24 at
  `z` exceeds `-a - t₀`;
* `L4a` `LimitRowRegularScaleWindowNbhdCaptureStatement'` — the surviving neighbourhood carries
  the row points over a compact set of an atlas chart.

`L2`, the row hypotheses of Theorem 9.24 at `zs k`, is `selbr_window_rows_thm924`
(`Thm1528WindowNeighbourhoodProof.lean`), and Theorem 9.24 itself is `thm924`.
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

/-- The tail window family of the subsequence `φ ∘ σ`. -/
abbrev lrwcP [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (σ : ℕ → ℕ) (M : ℕ) (a₀ : ℝ) (o : Option ℕ) :=
  limitRowWindow Z (φ ∘ σ) R M a₀ o

/-- The tail window correspondence of the subsequence `φ ∘ σ`. -/
abbrev lrwcC [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (σ : ℕ → ℕ) (M : ℕ) (a₀ : ℝ) :=
  limitRowWindowCorrespondence Z (φ ∘ σ) R (thm1528SubseqCorrespondence Z φ R C σ) M a₀

/-- The regular part of the window limit as a Ricci flow spacetime. -/
abbrev lrwcRS {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
    (hS : Setting P C J H) (hIn : ∀ o, (P o).times.Nontrivial) :=
  regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible' none

variable (E) in
/-- **Child `L1` (base point).** In the frozen setting and on a window `Setting` of the tail
`M` of `φ ∘ σ`: a scale `ρ' ≤ 1`, a radius threshold `e ≥ n ρ'` and a time `t₀` with
`-a - (ρ'/2)² < t₀ < -a`, and a point `z` of the window limit at `t₀` with row approximants
`zs k` (within the window correspondence) of curvature radius `> e`, each within `ρ'/8` of the
row point `xs (k + M)` at time `t₀` (the same point of the row manifold, its worldline). -/
def LimitRowRegularScaleWindowBaseStatement' : Prop :=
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
/-- **Child `L3` (survival past `-a`).** In the situation of `L1`, if `z` is regular and the
unscathed time `T* ∈ (0, (ρ'/2)²]` of Theorem 9.24 at `z` has clause (b) for the density of the
limit pole flow (`v^∞` tends to `0` on slice balls as `t ↗ t₀ + T*`, under the guard), then
`T* > -a - t₀`. -/
def LimitRowRegularScaleWindowSurvivalStatement' : Prop :=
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
/-- **Child `L4a` (chart capture from the surviving neighbourhood).** In the situation of `L1`,
if `z` is regular and `P°(z; ρ'/2, -(ρ'/2)², T*)`, with `T* > -a - t₀`, lies in `ℛ*`, is
unscathed and has `|Rm| ≤ (ρ'/2)⁻²` (the output of Theorem 9.24 and `L3`), then along a further
subsequence a member of the atlas form of Theorem 9.21 carries the row points over a compact
set of chart points (the conclusion of `LimitRowRegularScaleWindowChartStatement'` on this
window). -/
def LimitRowRegularScaleWindowNbhdCaptureStatement' : Prop :=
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
          ∃ K : ConvergenceChart (fun o => lrwcP Z φ R σ M a₀ (Option.map ns o))
            ((lrwcC Z φ R C σ M a₀).reindex (Option.map ns)) (∅ ∩ Ioo a₀ 0),
          ∃ L : Set K.lim.Carrier, IsCompact L ∧ ∃ _ : -a ∈ K.lim.times,
            ∀ k, ∃ q ∈ L, ∃ h : -s (ns k + M) ∈ (K.chart k).times,
              -s (ns k + M) ∈ K.lim.times ∧
              (show (Z (φ (σ (ns k + M)))).M from
                Subtype.val ((K.chart k).toSpaceTime (K.toCarrier k q, ⟨_, h⟩)).point) =
                (show (Z (φ (σ (ns k + M)))).M from (xs (ns k + M)).point.val)

/-- **The chart capture over `L1`, `L3`, `L4a`** (with `L2 = selbr_window_rows_thm924` and
Theorem 9.24). -/
theorem limitRowRegularScaleWindowChart'_of_children
    (h1 : LimitRowRegularScaleWindowBaseStatement'.{u} E)
    (h3 : LimitRowRegularScaleWindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRegularScaleWindowNbhdCaptureStatement'.{u} E) :
    LimitRowRegularScaleWindowChartStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  have hZ' := isLimitRowSlabLimit_subseq hZ hσ
  obtain ⟨M, hM⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' (-a - 1)
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have ha₀ : -a - 1 < -a := by linarith
  -- `L1`: the base point
  obtain ⟨ρ', e, t₀, hρ', hρ1, hne, hlo, hhi, ht₀, hgap, z, zs, hzt, hconv, hrad, hprox⟩ :=
    h1 Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ (-a - 1) ha₀ M hlt hS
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
  -- `L3`: survival past `-a`
  have hsurv := h3 Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ (-a - 1) ha₀
    M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs
    fun hlt' hg D' hD' vInf hv => ((hab hlt' hg).2 D' hD').2.1 vInf hv
  -- `L4a`: the chart capture
  obtain ⟨ns, hns, K, L, hL, hT, hgood⟩ := h4 Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf
    ha' μ hvar hμ (-a - 1) ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv
    hrad hprox h Tstar hTs hsub hU hRm hsurv
  exact ⟨-a - 1, ha₀, M, ns, hns, K, L, hL, hT, hgood⟩

/-- **The frozen point-limit statement over `L1`, `L3`, `L4a`.** -/
theorem limitRowRegularScalePointLimit'_of_windowChildren
    (h1 : LimitRowRegularScaleWindowBaseStatement'.{u} E)
    (h3 : LimitRowRegularScaleWindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRegularScaleWindowNbhdCaptureStatement'.{u} E) :
    LimitRowRegularScalePointLimitStatement'.{u} E :=
  limitRowRegularScalePointLimit'_of_local <|
    limitRowRegularScalePointLimitLocal'_of_windowCapture <|
      limitRowRegularScaleWindowCapture'_of_chart <|
        limitRowRegularScaleWindowChart'_of_children h1 h3 h4

end RicciFlow.Bamler.Structure
