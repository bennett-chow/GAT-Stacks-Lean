/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtension
import RicciFlow.Bamler.MetricFlow.ParabolicLimitSmoothSet
import RicciFlow.Bamler.MetricFlow.ParabolicLimitStageIdentification
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingCore
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingB8

/-!
# Theorem 9.24: unscathed parabolic neighbourhoods with bounded curvature pass to the limit

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, Theorem
9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6197–6215, and its proof with Claim
9.24.1, l.6228–6288. The statement is scout S-924B's frozen `thm924` (probe `S924BProbe.lean`
l.138–181); the proof is scout S-924D's assembly (§4; probe `S924DProbe.lean` l.693–717).

## Main result

- `thm924`: if `x_i → x_∞` within the correspondence, `t(x_∞) < sup I^∞`, and eventually
  `x_i ∈ R^i` with `P°(x_i; D, -T⁻, T⁺)` unscathed, `|Rm| ≤ C` there and `|B(x_i, D)| ≥ c > 0`,
  then `x_∞ ∈ R*`, and for some `T* ∈ (0, T⁺]` the neighbourhood `P°(x_∞; D, -T⁻, T*)` of the
  regular part `R^∞` lies in `R*`, is unscathed and has `|Rm| ≤ C`; if moreover `T* < T⁺` and
  `t(x_∞) + T*` is below a time of `I^∞`, then (a) no point of it survives until `t(x_∞) + T*`,
  and (b) for every `D′ < D` the sups of `K(x̃, ·)`, `v^∞` and `ṽ` over `B(x_∞, D′)(t)` tend to
  `0` as `t ↗ t(x_∞) + T*`.

## Route (S-924D §4; proof repairs are routes, not grounds)

1. B6's headline `exists_unscathedTime`, with `T* := unscathedTime R^∞ x_∞ D T⁻ T⁺`: `x_∞ ∈ R^∞`,
   `x_∞ ∈ R*`, `0 < T* ≤ T⁺`, the cap, unscathedness, `|Rm| ≤ C`, the uniform clause (U), and,
   under the guard, (a) and `sup v^∞ → 0` (TeX l.6264–6269).
2. B7 `openParabolicNbhd_subset_smoothSet`, from the cap and (U): `P_∞ ⊆ R*` of the original
   sequence (l.6270–6271).
3. (b) for one `D′ ∈ (0, D)` (l.6275–6287): a backward time `a′ ∈ (-T⁻, 0)` above a time of
   `I^∞` (`Setting.leftOpen`, Mathlib's `exists_between`); B6.S `exists_stage_gt_unscathedTime`:
   a stage `St` past `T*`, a subsequence `φ`, and at `D₁ = (D′ + r′)/2` a further `ψ` with
   `P°(x_∞; D₁, a′, T*)` unscathed and in `R*` along `St.sub ∘ φ ∘ ψ`, shrunk to `D′` by
   monotonicity; the SI bridge `exists_stageIdentification` with `θ = φ ∘ ψ` (Claim 9.24.1 (a),
   (b)): `κ` and B8's bundle on `St.reindex (θ ∘ κ)`; `b8_core` on that stage (Claim 9.24.1 (c),
   review R-B4C A3) with B6's `sup v^∞ → 0`. For `D′ ≤ 0` the slice ball is empty
   (`RicciFlowSpacetime.supTendstoZero_sliceBall_of_nonpos`).

## Corrections and label

`thm924` is **C**, on the grounds already recorded for Theorem 9.24. V-9
(the project notes): Claim 2, the hypothesis `htop`,
`t(x_∞) < sup I^∞` (as printed the theorem fails when `t(x_∞) = max I^∞`); in (b), `x̃` later than
`t(x_∞) + T*`, `t* > t(x_∞) + T*` and the limit as `t ↗ t(x_∞) + T*`. The guard of (a) and (b),
`T* < T⁺` and a time of `I^∞` above `t(x_∞) + T*`, is the paper's own condition (TeX l.6206,
`t(x_∞) + T* < sup I^∞`), not a correction (review R-924 F2); the existential form also reads
correctly when `I^∞` is unbounded above. `R*` is Thm 9.21's atlas form (the owner's
decision of 2026-11-01), and Claim 9.24.1 enters on B4ab's grounds (a further subsequence `κ`, the
chartwise isometry of the atlas form, V-9's window below a time of `I^∞`). Parabolic
neighbourhoods are taken in the regular parts as Ricci flow spacetimes, and "sup → 0" is B9's
`SupTendstoZero`. The hypotheses are given, not grounds. No K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Theorem 9.24** (`Thm_conv_parab_nbhd`, TeX l.6202–6215; proof l.6228–6288 with Claim
9.24.1), S-924B's frozen statement (probe l.138–181) with the V-9 corrections: the added
hypothesis `t(x_∞) < sup I^∞`; in (b) `x̃` later than `t(x_∞) + T*`, `t* > t(x_∞) + T*` and the
limit as `t ↗ t(x_∞) + T*`. (a) and (b) hold under the paper's guard (TeX l.6206): `T* < T⁺` and a
time of `I^∞` above `t(x_∞) + T*`. Parabolic neighbourhoods are taken in
the regular parts `R^i`, `R^∞` as Ricci flow spacetimes, and `R*` in Thm 9.21's atlas form.
Route (S-924D §4): B6's headline with `T* := unscathedTime`, B7 for `P_∞ ⊆ R*`, and for (b) at
each `D′ ∈ (0, D)` B6.S, the SI bridge and `b8_core` on the SI stage. Label C (V-9's `htop` and
(b)'s time shifts, the atlas form, B4ab's grounds for Claim 9.24.1). -/
theorem thm924 {H : ℝ≥0} (hS : Setting P C J H) (hI : ∀ o, (P o).times.OrdConnected)
    (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
    (xInf : (P none).flow.SpaceTime) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (htop : ∃ s ∈ I none, (xInf.time : ℝ) < s)
    (D Tm Tp Cc c : ℝ) (hD : 0 < D) (hTm : 0 < Tm) (hTp : 0 < Tp) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc ∧
      ENNReal.ofReal c ≤ regularBallVolume hI hIn hcompat (some n) (xs n) D) :
    xInf ∈ smoothSet C J hI hIn hcompat ∧
      ∃ h : xInf ∈ (P none).flow.regularPart, ∃ Tstar ∈ Ioc 0 Tp,
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm
          Tstar ⊆ smoothSet C J hI hIn hcompat ∧
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, h⟩ D Tm Tstar ∧
        (regularSpacetime hI hIn hcompat none).RmBoundedOn
          ((regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm Tstar) Cc ∧
        (Tstar < Tp → (∃ s ∈ I none, (xInf.time : ℝ) + Tstar < s) →
          -- (a) no point of `P°(x_∞; D, -T⁻, T*)` survives until `t(x_∞) + T*`
          (∀ z ∈ (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ D Tm Tstar,
            (xInf.time : ℝ) + Tstar ∉ (regularSpacetime hI hIn hcompat none).survivalTimes z) ∧
          -- (b) the three sups over `B(x_∞, D')(t)` tend to `0` as `t ↗ t(x_∞) + T*`
          ∀ D' < D,
            (∀ xt : (P none).flow.SpaceTime, (xInf.time : ℝ) + Tstar < (xt.time : ℝ) →
              (regularSpacetime hI hIn hcompat none).SupTendstoZero
                ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
                ((xInf.time : ℝ) + Tstar)
                (fun z => (P none).flow.regularPartHeatKernel xt z.1)) ∧
            (∀ vInf : (P none).flow.SpaceTime → ℝ,
              IsChartDensityBefore (P none).flow ((xInf.time : ℝ) + Tstar)
                ((P none).conjugate.restrict (P none).flow inter_subset_left) vInf →
              (regularSpacetime hI hIn hcompat none).SupTendstoZero
                ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
                ((xInf.time : ℝ) + Tstar) (fun z => vInf z.1)) ∧
            (∀ tstar : ℝ, (xInf.time : ℝ) + Tstar < tstar →
              ∀ (μ : ((P none).flow.restrict (inter_subset_left :
                  (P none).times ∩ Iio tstar ⊆ (P none).times)).ConjugateHeatFlow)
                (vt : (P none).flow.SpaceTime → ℝ),
                IsChartDensityBefore (P none).flow tstar μ vt →
                (regularSpacetime hI hIn hcompat none).SupTendstoZero
                  ((regularSpacetime hI hIn hcompat none).sliceBall ⟨xInf, h⟩ D')
                  ((xInf.time : ℝ) + Tstar) (fun z => vt z.1))) := by
  -- B6's headline, `T* := unscathedTime`; B7 from the cap and (U)
  obtain ⟨h, hsm, hT0, hTp', hcap, hU, hRm, hUni, hab⟩ :=
    exists_unscathedTime hS hI hIn hcompat xInf xs hconv htop D Tm Tp Cc c hD hTm hTp hc hP
  have hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  refine ⟨hsm, h, _, ⟨hT0, hTp'⟩,
    openParabolicNbhd_subset_smoothSet hS hI hIn hcompat xs ⟨xInf, h⟩ hcap hUni, hU, hRm,
    fun hlt hguard => ⟨(hab hlt hguard).1, fun D' hD' => ?_⟩⟩
  -- (b) at one `D'`; for `D' ≤ 0` the slice ball is empty
  rcases le_or_gt D' 0 with hD'0 | hD'0
  · exact ⟨fun _ _ => RicciFlowSpacetime.supTendstoZero_sliceBall_of_nonpos _ hD'0 _ _,
      fun _ _ => RicciFlowSpacetime.supTendstoZero_sliceBall_of_nonpos _ hD'0 _ _,
      fun _ _ _ _ _ => RicciFlowSpacetime.supTendstoZero_sliceBall_of_nonpos _ hD'0 _ _⟩
  -- a backward time `a' ∈ (-T⁻, 0)` above a time `s₀` of `I^∞`
  obtain ⟨s₀, hs₀, hs₀t⟩ := hS.leftOpen none _ ((P none).subset xInf.time.2)
  obtain ⟨a', ha'1, ha'0⟩ := exists_between (max_lt (neg_lt_zero.2 hTm) (sub_neg.2 hs₀t))
  have ha'm : -Tm < a' := (le_max_left _ _).trans_lt ha'1
  have hs₀a' : s₀ < (xInf.time : ℝ) + a' := by linarith [(le_max_right _ _).trans_lt ha'1]
  -- B6.S: a stage past `T*`, then `P°(x_∞; D', a', T*)` unscathed and in `R*` along `φ ∘ ψ`
  obtain ⟨a, b, r, haa', hTb, hD'r, St, hSt, φ, hφ, _, -, -, r', hD'r', hr'r, -, hD₁⟩ :=
    exists_stage_gt_unscathedTime hS hI hIn hcompat xInf xs hconv D Tm Tp Cc c hD hTm hTp hc hP
      h hlt hguard hD' ha'm ha'0 ⟨s₀, hs₀, hs₀a'⟩
  obtain ⟨ψ, hψ, hU₁, hR₁⟩ := hD₁ ((D' + r') / 2) ⟨by linarith, by linarith⟩
  have hle : D' ≤ (D' + r') / 2 := by linarith
  obtain ⟨sg, hsg, hTsg⟩ := hguard
  -- the SI bridge (Claim 9.24.1 (a), (b)) on `St.reindex (φ ∘ ψ ∘ κ)`, then `b8_core` there
  obtain ⟨κ, hκ, ⟨X⟩⟩ := exists_stageIdentification hS St hconv h (hφ.comp hψ) hD'0 hD'r
    haa'.le ha'0 hT0 hTb.le ⟨s₀, hs₀, hs₀a'.le⟩ ⟨sg, hsg, hTsg.le⟩
    (hU₁.mono hle le_rfl)
    ((image_mono (RicciFlowSpacetime.openParabolicNbhd_mono hle le_rfl)).trans hR₁)
  exact b8_core hS _ (hSt.reindex (hφ.comp hψ |>.comp hκ)) xInf h hbase haa'.le ha'0 hT0 hTb
    ⟨sg, hsg, hTsg⟩ X ((hab hlt ⟨sg, hsg, hTsg⟩).2 D' hD')

end Bamler.MetricFlow.SmoothConvergence
