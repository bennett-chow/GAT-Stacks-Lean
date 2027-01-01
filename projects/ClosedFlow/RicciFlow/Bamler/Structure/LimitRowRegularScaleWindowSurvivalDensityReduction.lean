/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalProof

/-! # `L3-D` over Theorem 9.24 and a density bound under unscathedness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (l.4768–4870);
Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202), clause (b).

`limitRowRegularScaleWindowSurvivalDensity'_of_unscathed` proves the child `L3-D`
(`LimitRowRegularScaleWindowSurvivalDensityStatement'`) over one child, `L3-DU`
(`LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'`): the same density lower bound
at a time `t₀ + T`, `T ≤ -a - t₀`, but under the additional hypotheses that
`P°(z; ρ'/2, -(ρ'/2)², T)` is unscathed, lies in `ℛ*` and has `|Rm| ≤ (ρ'/2)⁻²` (the output of
Theorem 9.24).

*Proof over the child.* Theorem 9.24 at `z` (`thm924`, with the row hypotheses
`selbr_window_rows_thm924`) gives an unscathed time `T₂ ∈ (0, (ρ'/2)²]`. If `T* ≤ T₂`, then `L3-DU`
applies at `T*` (monotonicity in the forward time). If `T₂ < T*`, then `T₂ < -a - t₀ < (ρ'/2)²`,
and `L3-DU` at `T₂` contradicts clause (b) of Theorem 9.24 for `v^∞` (`limitRowWindowLimitDensity`).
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
/-- **Child `L3-DU` (density lower bound on an unscathed neighbourhood).** The binders of `L3-D`;
for `T ∈ (0, (ρ'/2)²]` with `T ≤ -a - t₀` such that `P°(z; ρ'/2, -(ρ'/2)², T)` lies in `ℛ*`, is
unscathed and has `|Rm| ≤ (ρ'/2)⁻²`, there are `D' < ρ'/2` and `c > 0` such that at times `t`
arbitrarily close below `t₀ + T` some point of the worldline of a point of `B(z, D')` has
`v^∞ ≥ c`.

*Why it is true* (Bamler III, proof of `Lem_tdrrm`). The floor `f ≤ ρ⁻¹` at `xs` at time `-s`
and the curvature bound `r_Rm > e ≥ n ρ'` at `zs` (with `xs` within `ρ'/8` of `zs` at `t₀`) give
a uniform lower bound `c` of the row pole densities on the static worldline of `xs` over
`[t₀, -s]`, which contains `[t₀, t₀ + T)` eventually since `s → a`. On the unscathed
`P°(z; ρ'/2, -(ρ'/2)², T) ⊆ ℛ*` the smooth convergence carries these worldline points to points
of worldlines of `B(z, D')`, `D' ∈ (ρ'/8, ρ'/2)`, and the bound passes to `v^∞` by
`lrws_le_limitRowStarDensity_of_eventually`. -/
def LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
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
      ∀ (h : z ∈ (lrwcP Z φ R σ M a₀ none).flow.regularPart) (T : ℝ),
        T ∈ Ioc 0 ((ρ' / 2) ^ 2) → T ≤ -a - t₀ →
        Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2)
          ((ρ' / 2) ^ 2) T ⊆ smoothSet (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
            hS.ordConnected_times hIn hS.regularPartsCompatible' →
        (lrwcRS hS hIn).IsOpenUnscathed ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) T →
        (lrwcRS hS hIn).RmBoundedOn
          ((lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) T)
          ((ρ' / 2) ^ 2)⁻¹ →
        ∃ D' < ρ' / 2, ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ →
          ∃ t ∈ Ioo ((z.time : ℝ) + T - δ) ((z.time : ℝ) + T),
            ∃ y ∈ (lrwcRS hS hIn).sliceBall ⟨z, h⟩ D', ∃ zz,
              (lrwcRS hS hIn).SurvivesTo y t zz ∧
                c ≤ limitRowStarDensity R hZ.2.1
                  (R.flow.restrictSpaceTimeEquiv inter_subset_right zz.1).val

/-- **`L3-D` over `L3-DU`** (see the module docstring). -/
theorem limitRowRegularScaleWindowSurvivalDensity'_of_unscathed
    (hDU : LimitRowRegularScaleWindowSurvivalDensityUnscathedStatement'.{u} E) :
    LimitRowRegularScaleWindowSurvivalDensityStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn
    ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hle
  have hZ' := isLimitRowSlabLimit_subseq hZ hσ
  -- the row hypotheses of Theorem 9.24, then Theorem 9.24 at `z`
  obtain ⟨α, hα, hP⟩ := selbr_window_rows_thm924 hlim hZ' hS hIn (extend z zs) hconv hρ' hρ1
    hne (by change a₀ + ρ' ^ 2 < (z.time : ℝ); rw [hzt]; exact hlo)
    (by change (z.time : ℝ) < -ρ' ^ 2; rw [hzt]; exact hhi) hrad
  have htop : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo a₀ 0, (z.time : ℝ) < s' :=
    ⟨t₀ / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
  obtain ⟨-, h₂, T₂, hT₂, hsub, hU, hRm, hab⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' z zs hconv htop (ρ' / 2) ((ρ' / 2) ^ 2) ((ρ' / 2) ^ 2)
    ((ρ' / 2) ^ 2)⁻¹ α (by positivity) (by positivity) (by positivity) hα hP
  have hDU' := hDU Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt
    hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h
  rcases le_or_gt Tstar T₂ with hT | hT
  · -- `T* ≤ T₂`: `L3-DU` at `T*`
    exact hDU' Tstar hTs hle
      ((image_mono ((lrwcRS hS hIn).openParabolicNbhd_mono_right _ hT)).trans hsub)
      (hU.mono_right hT)
      (hRm.mono ((lrwcRS hS hIn).openParabolicNbhd_mono_right _ hT))
  · -- `T₂ < T*`: `L3-DU` at `T₂` contradicts clause (b) of Theorem 9.24
    exfalso
    have hle₂ : T₂ ≤ -a - t₀ := by linarith
    obtain ⟨D', hD', c, hc, hlow⟩ := hDU' T₂ hT₂ hle₂ hsub hU hRm
    have hlt₂ : T₂ < (ρ' / 2) ^ 2 := by linarith
    have hg : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo a₀ 0, (z.time : ℝ) + T₂ < s' :=
      ⟨-a / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
    obtain ⟨δ, hδ, hsup⟩ := ((hab hlt₂ hg).2 D' hD').2.1 _
      (limitRowWindowLimitDensity E Y Z (φ ∘ σ) R hZ.2.1 M a₀ ((z.time : ℝ) + T₂)) c hc
    obtain ⟨t, ht, y, hy, zz, hzz, hczz⟩ := hlow δ hδ
    have := hsup t ht y hy zz hzz
    linarith

end RicciFlow.Bamler.Structure
