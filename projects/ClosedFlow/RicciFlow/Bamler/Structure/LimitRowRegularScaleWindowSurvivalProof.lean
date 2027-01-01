/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowCaptureAssembly
import RicciFlow.Bamler.Structure.LimitRowWindowLimitDensity

/-! # Survival past `-a` (`L3`) over a density lower bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (l.4768–4870) and
l.7248–7285; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202),
clause (b).

`limitRowRegularScaleWindowSurvival'_of_density` proves the frozen child `L3`
(`LimitRowRegularScaleWindowSurvivalStatement'`) over one child,
`LimitRowRegularScaleWindowSurvivalDensityStatement'` (`L3-D`, the density lower bound): if
`T* ≤ -a - t₀`, then for some `D' < ρ'/2` and `c > 0` the limit pole density
`v^∞ = limitRowStarDensity` is `≥ c` at points of worldlines of `B(z, D')` at times arbitrarily
close below `t₀ + T*`.

*Proof over the child.* Suppose `T* ≤ -a - t₀`. Then `T* < (ρ'/2)²` and `t₀ + T* ≤ -a < -a/2`,
a window time, so clause (b) of Theorem 9.24 applies with `D'` and with `v^∞`, the chart density
of the window conjugate flow before every time (`limitRowWindowLimitDensity`):
`sup_{B(t)} v^∞ → 0` as `t ↗ t₀ + T*`. With `ε = c` this contradicts `L3-D`.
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
/-- **Child `L3-D` (density lower bound below the unscathed time).** The binders of `L3` (without
clause (b)); if `T* ≤ -a - t₀`, then for some `D' < ρ'/2` and `c > 0`, at times `t` arbitrarily
close below `t(z) + T*` some point of the worldline of a point of `B(z, D')` has
`v^∞ ≥ c`, where `v^∞ = limitRowStarDensity` is the limit pole density.

*Why it is true* (Bamler III, proof of `Lem_tdrrm`). The row pole potential satisfies
`f ≤ ρ⁻¹` at `xs` at time `-s` (the floor `RegularScaleFloor'`), and the curvature is bounded on
the static worldline of `xs` over `[t₀, -s]` (`r_Rm > e ≥ n ρ'` at `zs`, which is `ρ'/8`-close to
`xs`, and `-s - t₀ < (ρ'/2)²` eventually); the potential bound along this worldline
(`terminalPotential_curve_bound`) gives a uniform lower bound `c` of the row pole densities at
`xs` at times in `[t₀, -s]`. The worldline points of `xs` at a time `t < t(z) + T*` lie, in the
limit, on worldlines of the closed ball `B̄(z, ρ'/8 + o(1))`, so on worldlines of `B(z, D')` for
`D' ∈ (ρ'/8, ρ'/2)`; they exist as long as the limit neighbourhood of `z` is unscathed, which by
Theorem 9.24 at `z` (with `T⁺ = (ρ'/2)²`) and the same lower bound holds past `t(z) + T*`.
The lower bound passes to `v^∞` by `lrws_le_limitRowStarDensity_of_eventually`. -/
def LimitRowRegularScaleWindowSurvivalDensityStatement' : Prop :=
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
      ∀ (h : z ∈ (lrwcP Z φ R σ M a₀ none).flow.regularPart) (Tstar : ℝ),
        Tstar ∈ Ioc 0 ((ρ' / 2) ^ 2) →
        Tstar ≤ -a - t₀ →
        ∃ D' < ρ' / 2, ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ →
          ∃ t ∈ Ioo ((z.time : ℝ) + Tstar - δ) ((z.time : ℝ) + Tstar),
            ∃ y ∈ (lrwcRS hS hIn).sliceBall ⟨z, h⟩ D', ∃ zz,
              (lrwcRS hS hIn).SurvivesTo y t zz ∧
                c ≤ limitRowStarDensity R hZ.2.1
                  (R.flow.restrictSpaceTimeEquiv inter_subset_right zz.1).val

/-- **`L3` over `L3-D`** (see the module docstring). -/
theorem limitRowRegularScaleWindowSurvival'_of_density
    (hD : LimitRowRegularScaleWindowSurvivalDensityStatement'.{u} E) :
    LimitRowRegularScaleWindowSurvivalStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ a₀ ha₀ M hlt hS hIn
    ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox h Tstar hTs hb
  by_contra hcon
  have hle : Tstar ≤ -a - t₀ := not_lt.1 hcon
  obtain ⟨D', hD', c, hc, hlow⟩ := hD Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ
    hvar hμ a₀ ha₀ M hlt hS hIn ρ' e t₀ hρ' hρ1 hne hlo hhi ht₀ hgap z zs hzt hconv hrad hprox
    h Tstar hTs hle
  have hlt' : Tstar < (ρ' / 2) ^ 2 := by linarith
  have hg : ∃ s' ∈ Iic (0 : ℝ) ∩ Ioo a₀ 0, (z.time : ℝ) + Tstar < s' :=
    ⟨-a / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by rw [hzt]; linarith⟩
  obtain ⟨δ, hδ, hsup⟩ := hb hlt' hg D' hD' _
    (limitRowWindowLimitDensity E Y Z (φ ∘ σ) R hZ.2.1 M a₀ ((z.time : ℝ) + Tstar)) c hc
  obtain ⟨t, ht, y, hy, zz, hzz, hczz⟩ := hlow δ hδ
  have := hsup t ht y hy zz hzz
  linarith

end RicciFlow.Bamler.Structure
