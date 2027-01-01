/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowCaptureAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageCapture

/-! # The window capture over `L1`, `L3` and the point form `L4a′`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202, `thm924`), proof
of Claim 9.24.1 (l.6232–6275); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7248–7285.

An add-only sibling of `LimitRowRegularScaleWindowCaptureAssembly.lean`. The child `L4a′`
(`LimitRowRegularScaleWindowNbhdPointStatement'`) has the binders of `L4a` and concludes the
window point convergence of the row points directly, without an atlas member of Theorem 9.21.

* `LimitRowRegularScaleWindowPointStatement'`: window point convergence on a tail window;
* `limitRowRegularScaleWindowCapture'_of_windowPoint`: the window capture from it (the transport
  of `limitRowRegularScaleWindowCapture'_of_chart`);
* `limitRowRegularScaleWindowPoint'_of_children`: the window point convergence over `L1`, `L3`,
  `L4a′` (with `L2 = selbr_window_rows_thm924` and Theorem 9.24);
* `limitRowRegularScalePointLimit'_of_windowChildren'`: the frozen statement over them.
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

variable (E) in
/-- **Window point convergence on a tail window.** In the setting of
`LimitRowRegularScalePointLimitStatement' E`: for some `a₀ < -a` and tail `M`, along a further
subsequence `ns` of the window family of `φ ∘ σ`, the row points `xs (ns k + M)` (at the times
`-s (ns k + M)`) converge within the window correspondence to a limit point at time `-a`. -/
def LimitRowRegularScaleWindowPointStatement' : Prop :=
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
        ∃ a₀ < -a, ∃ M : ℕ,
        ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∃ (w : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
            (xw : ∀ k, (lrwcP Z φ R σ M a₀ (some (ns k))).flow.SpaceTime),
            (w.time : ℝ) = -a ∧
            (∀ k, ((xw k).time : ℝ) = -s (ns k + M) ∧
              (show (Z (φ (σ (ns k + M)))).M from Subtype.val (xw k).point) =
                (show (Z (φ (σ (ns k + M)))).M from (xs (ns k + M)).point.val)) ∧
            ((lrwcC Z φ R C σ M a₀).reindex (Option.map ns)).PointConvergesWithin
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w xw o).time)
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w xw
                o).point) (∅ ∩ Ioo a₀ 0)

variable (E) in
/-- **Child `L4a′` (point capture from the surviving neighbourhood).** The binders of `L4a`
(`LimitRowRegularScaleWindowNbhdCaptureStatement'`); the conclusion is the window point
convergence of the row points along a further subsequence `ns`, with limit at time `-a`. -/
def LimitRowRegularScaleWindowNbhdPointStatement' : Prop :=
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
            (xw : ∀ k, (lrwcP Z φ R σ M a₀ (some (ns k))).flow.SpaceTime),
            (w.time : ℝ) = -a ∧
            (∀ k, ((xw k).time : ℝ) = -s (ns k + M) ∧
              (show (Z (φ (σ (ns k + M)))).M from Subtype.val (xw k).point) =
                (show (Z (φ (σ (ns k + M)))).M from (xs (ns k + M)).point.val)) ∧
            ((lrwcC Z φ R C σ M a₀).reindex (Option.map ns)).PointConvergesWithin
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w xw o).time)
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w xw
                o).point) (∅ ∩ Ioo a₀ 0)

/-- **Window capture over window point convergence** (the transport of
`limitRowRegularScaleWindowCapture'_of_chart`). -/
theorem limitRowRegularScaleWindowCapture'_of_windowPoint
    (hpt : LimitRowRegularScaleWindowPointStatement'.{u} E) :
    LimitRowRegularScaleWindowCaptureStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  obtain ⟨a₀, ha₀, M, ns, hns, w, xw, hw, hval, hc⟩ :=
    hpt Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  have hmono : StrictMono fun j => ns j + M := fun i j h => Nat.add_lt_add_right (hns h) M
  let f : Option ℕ → Option ℕ := fun o => Option.map (· + M) (Option.map ns o)
  let X₁ : ∀ o, ((limitRowFamily Z (φ ∘ σ) R (f o)).restrict
      (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowWindow Z (φ ∘ σ) R M a₀ (Option.map ns o)) w xw
  have h1 : (restrictIndexedCorrespondence (fun o => limitRowFamily Z (φ ∘ σ) R (f o))
      ((thm1528SubseqCorrespondence Z φ R C σ).reindex f) (Ioo a₀ 0)).PointConvergesWithin
      (fun o => (X₁ o).time) (fun o => (X₁ o).point) (∅ ∩ Ioo a₀ 0) := hc
  let κ' : ℕ → ℕ := fun n => σ (ns n + M)
  let X : ∀ o, ((limitRowFamily Z φ R (Option.map κ' o)).restrict
      (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).flow.SpaceTime := fun o => match o with
    | none => X₁ none
    | some j => X₁ (some j)
  have hX : HEq X₁ X := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  have h2 := lrwc_window_transport (W := Ioo a₀ 0) (J := ∅ ∩ Ioo a₀ 0) C (Option.map σ) f
    (Option.map κ') (funext fun o => by cases o <;> rfl) (thm1528_subseq_domains_eq Z φ σ)
    (thm1528_subseq_family_heq Z φ σ R) (thm1528SubseqCorrespondence_heq Z φ R C σ) hX h1
  exact ⟨a₀, ha₀, fun n => ns n + M, hmono, X, hw, fun n => hval n, h2⟩

/-- **Window point convergence over `L1`, `L3`, `L4a′`** (with `L2 = selbr_window_rows_thm924`
and Theorem 9.24). -/
theorem limitRowRegularScaleWindowPoint'_of_children
    (h1 : LimitRowRegularScaleWindowBaseStatement'.{u} E)
    (h3 : LimitRowRegularScaleWindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRegularScaleWindowNbhdPointStatement'.{u} E) :
    LimitRowRegularScaleWindowPointStatement'.{u} E := by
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
  -- `L4a′`: the point capture
  obtain ⟨ns, hns, w, xw, hw, hval, hc⟩ := h4 Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf
    ha' μ hvar hμ (-a - 1) ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv
    hrad hprox h Tstar hTs hsub hU hRm hsurv
  exact ⟨-a - 1, ha₀, M, ns, hns, w, xw, hw, hval, hc⟩

/-- **The window capture over `L1`, `L3`, `L4a′`.** -/
theorem limitRowRegularScaleWindowCapture'_of_children'
    (h1 : LimitRowRegularScaleWindowBaseStatement'.{u} E)
    (h3 : LimitRowRegularScaleWindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRegularScaleWindowNbhdPointStatement'.{u} E) :
    LimitRowRegularScaleWindowCaptureStatement'.{u} E :=
  limitRowRegularScaleWindowCapture'_of_windowPoint
    (limitRowRegularScaleWindowPoint'_of_children h1 h3 h4)

/-- **The frozen point-limit statement over `L1`, `L3`, `L4a′`.** -/
theorem limitRowRegularScalePointLimit'_of_windowChildren'
    (h1 : LimitRowRegularScaleWindowBaseStatement'.{u} E)
    (h3 : LimitRowRegularScaleWindowSurvivalStatement'.{u} E)
    (h4 : LimitRowRegularScaleWindowNbhdPointStatement'.{u} E) :
    LimitRowRegularScalePointLimitStatement'.{u} E :=
  limitRowRegularScalePointLimit'_of_local <|
    limitRowRegularScalePointLimitLocal'_of_windowCapture <|
      limitRowRegularScaleWindowCapture'_of_children' h1 h3 h4

variable (E) in
/-- **Child `L4a′-S` (stage capture of the row worldlines).** The binders of `L4a`; along a
further subsequence `ns`, points `yw k` on the static worldlines of the row points
`xs (ns k + M)` (same manifold point, at the stage times `t(zs (ns k)) + (-a - t₀)`) converge
within the window correspondence to a limit point at time `-a`, and the times `-s (ns k + M)`
lie in the window. Route: `lrws_exists_stageIdentification` at `σ₀ = -a - t₀`, the capture of
`B(zs, r)` by the stage, the `∂_t` invariance of row chart points, compactness of the stage ball
and Claim 9.24.1(b) with `PointConvergesWithin.of_tendsto_edist`. -/
def LimitRowRegularScaleWindowStageRowCaptureStatement' : Prop :=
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
                o).point) (∅ ∩ Ioo a₀ 0)

variable (E) in
/-- **Child `L4a′-T` (time shift along static row worldlines).** If points `yw k` on the static
worldlines of the row points `xs (ns k + M)` converge within the window correspondence to a limit
point at time `-a`, then so do the row points themselves, at their times `-s (ns k + M) → -a`.
Ground: the floor `r_Rm ≥ ρ` at `xs` and Proposition 9.16(a) (`d_{W₁}(δ_{x(t)}, ν_{x(t'); t})
≤ C √(t' - t)`) with the reproduction formula and the kernel contraction. -/
def LimitRowRegularScaleWindowTimeShiftStatement' : Prop :=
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
      ∀ (a₀ : ℝ), a₀ < -a → ∀ (M : ℕ),
        (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
      ∀ (_ : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
          (bamlerHn (Module.finrank ℝ E))),
      ∀ (ns : ℕ → ℕ), StrictMono ns →
      ∀ (w : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (yw : ∀ k, (lrwcP Z φ R σ M a₀ (some (ns k))).flow.SpaceTime),
        (w.time : ℝ) = -a →
        (∀ k, (show (Z (φ (σ (ns k + M)))).M from Subtype.val (yw k).point) =
          (show (Z (φ (σ (ns k + M)))).M from (xs (ns k + M)).point.val)) →
        (∀ k, -s (ns k + M) ∈ (lrwcP Z φ R σ M a₀ (some (ns k))).times) →
        ((lrwcC Z φ R C σ M a₀).reindex (Option.map ns)).PointConvergesWithin
          (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w yw o).time)
          (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w yw
            o).point) (∅ ∩ Ioo a₀ 0) →
          ∃ xw : ∀ k, (lrwcP Z φ R σ M a₀ (some (ns k))).flow.SpaceTime,
            (∀ k, ((xw k).time : ℝ) = -s (ns k + M) ∧
              (show (Z (φ (σ (ns k + M)))).M from Subtype.val (xw k).point) =
                (show (Z (φ (σ (ns k + M)))).M from (xs (ns k + M)).point.val)) ∧
            ((lrwcC Z φ R C σ M a₀).reindex (Option.map ns)).PointConvergesWithin
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w xw o).time)
              (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (Option.map ns o)) w xw
                o).point) (∅ ∩ Ioo a₀ 0)

/-- **`L4a′` over its children `L4a′-S` and `L4a′-T`.** -/
theorem limitRowRegularScaleWindowNbhdPoint'_of_children
    (hS' : LimitRowRegularScaleWindowStageRowCaptureStatement'.{u} E)
    (hT' : LimitRowRegularScaleWindowTimeShiftStatement'.{u} E) :
    LimitRowRegularScaleWindowNbhdPointStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn
    ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hsub hU hRm hsurv
  obtain ⟨ns, hns, w, yw, hw, hval, hmem, hc⟩ := hS' Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt
    hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv
    hrad hprox h Tstar hTs hsub hU hRm hsurv
  obtain ⟨xw, hxw, hc'⟩ := hT' Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf a₀ ha₀ M hlt hS
    ns hns w yw hw hval hmem hc
  exact ⟨ns, hns, w, xw, hw, hxw, hc'⟩

end RicciFlow.Bamler.Structure
