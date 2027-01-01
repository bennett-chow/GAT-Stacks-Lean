/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateStage
import RicciFlow.Bamler.MetricFlow.ParabolicLimitVanishingSup

/-!
# Theorem 9.24(b): glue for the core of lane B8

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, Theorem
9.24(b) (`Thm_conv_parab_nbhd`) and its proof, TeX `synthflow31-arxiv-2.tex` l.6209–6212 and
l.6275–6287, with Claim 9.24.1(b), (c) (l.6248–6249). Planned by scout S-924D (§3, §4; probe
`S924DProbe.lean` l.157–169 and l.559–578), after S-924C. These are the parts of the planned file
that do not need lane B4c-G; the core `b8_core` is in `ParabolicLimitVanishingB8` (Air's lane 1).

## Main results

- `RicciFlowSpacetime.supTendstoZero_sliceBall_of_nonpos`: over a slice ball of radius `D' ≤ 0`
  every `SupTendstoZero` holds (the frozen Theorem 9.24(b) quantifies over every `D' < D`).
- `RicciFlowSpacetime.SupTendstoZero.mono_fun`: `SupTendstoZero` passes to a smaller function (the
  `ṽ` clause via `max(ṽ, 0)`).
- `ParabolicStage.IdentifiesWith.eqOn_stageIdentification`: B4c's `IdentifiesWith` and B8's bundle
  `StageIdentification` on the same stage give B8.1's hypothesis `hwχ`, `w = f ∘ χ` on
  `(a', T*) × Y`. By R-B4C's advisory A3 this stage is `St.reindex (θ ∘ κ)`, on which Claim
  9.24.1(b) holds along the stage's own subsequence.
- `exists_between_param`: a time `b' ∈ (T*, b]` with `t₀ + b' < u`.

## Corrections and labels

V-9 (the project notes, Claim 2, item (b)): the limits are taken as
`t ↗ t(x_∞) + T*`, with `t* > t(x_∞) + T*`; the times here are already in that form. Every
declaration is **P**; the bundle and `IdentifiesWith` are given. No C, no K.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

/-- **Over a slice ball of nonpositive radius every `SupTendstoZero` holds** (Theorem 9.24(b),
TeX l.6209–6212, for `D' ≤ 0`, where `B(x_∞, D')` is empty; S-924D §4, probe l.159). The frozen
statement quantifies over every `D' < D`, and the assembly settles `D' ≤ 0` here. V-9: the limit
time `t(x_∞) + T*` (Claim 2, item (b)) is the free `T`. Label P. -/
theorem supTendstoZero_sliceBall_of_nonpos (x : 𝓜) {D' : ℝ} (hD : D' ≤ 0) (T : ℝ)
    (f : 𝓜 → ℝ) : 𝓢.SupTendstoZero (𝓢.sliceBall x D') T f :=
  fun _ _ => ⟨1, one_pos, fun _ _ _ hy _ _ =>
    absurd hy.2 (by simp [ENNReal.ofReal_of_nonpos hD])⟩

/-- **`SupTendstoZero` passes to a smaller function** (Theorem 9.24(b), TeX l.6209–6212, the `ṽ`
clause: `ṽ ≤ max(ṽ, 0)`, and B4c-G extends `max(ṽ, 0)`; S-924D §3, probe l.165). V-9: no
correction bears on this step. Label P. -/
theorem SupTendstoZero.mono_fun {B : Set 𝓜} {T : ℝ} {f g : 𝓜 → ℝ} (hfg : ∀ z, f z ≤ g z)
    (h : 𝓢.SupTendstoZero B T g) : 𝓢.SupTendstoZero B T f :=
  fun ε hε =>
    let ⟨δ, hδ, h'⟩ := h ε hε
    ⟨δ, hδ, fun t ht y hy z hz => (hfg z).trans_lt (h' t ht y hy z hz)⟩

end RicciFlow.Geometry.RicciFlowSpacetime

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **`IdentifiesWith` on the bundle's stage gives `w = f ∘ χ`** (Theorem 9.24(b), proof TeX
l.6275–6278, the extension `ṽ′ = ṽ ∘ χ` of Claim 9.24.1(c), l.6249, read through Claim
9.24.1(b), l.6248; S-924D §3, probe l.560; R-B4C item 4). If `w` identifies with `f` on the stage
`St` up to `b'` (B4c.3 or B4c-G) and `X` is B8's bundle on the same stage with `a ≤ a'` and
`T* < b' ≤ b`, then `w (σ, y) = f (χ (σ, y))` on `(a', T*) × Y`: B8.1's `hwχ`. The bundle's
`mem_smoothSet` and `tendsto_within` are `IdentifiesWith`'s premises at `z = χ (σ, y)`, with the
stage chart points `ys k = ψ′_k(y, σ)`. By R-B4C A3 both live on `St.reindex (θ ∘ κ)`, the stage
of Claim 9.24.1(b). V-9 (Claims 4(e), 4(f)): `f` is read on `R*` only, on windows ending before
the terminal times. Label P. -/
theorem ParabolicStage.IdentifiesWith.eqOn_stageIdentification
    {St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r} {b' : ℝ} {w : ℝ × St.domain → ℝ}
    {f : (P none).flow.SpaceTime → ℝ} (hw : St.IdentifiesWith C J b' w f)
    {xInf : (P none).flow.SpaceTime} {h : xInf ∈ (P none).flow.regularPart} {D' a' Tstar : ℝ}
    (X : StageIdentification C J St xInf h D' a' Tstar) (ha : a ≤ a') (hTb' : Tstar < b')
    (hb' : b' ≤ b) :
    ∀ σ ∈ Ioo a' Tstar, ∀ y ∈ X.Y, w (σ, y) = f (X.χ (σ, y)) := by
  intro σ hσ y hy
  have hσI : σ ∈ Icc a b := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  exact hw σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y (X.χ (σ, y)) (X.mem_smoothSet σ hσ y hy)
    (fun k => (St.chart k).toSpaceTime (St.toCarrier k y, ⟨_, St.times_mem k σ hσI⟩))
    (fun _ _ => rfl) (X.tendsto_within σ hσ y hy _ fun _ _ => rfl)

/-- **A time `b' ∈ (T*, b]` before a given time** (Theorem 9.24(b), proof TeX l.6275–6278: the
window of the extension `ṽ′` ends at `b' > T*` with `t(x_∞) + b'` before `t(x̃)`, resp. `t*`;
S-924D §3, probe l.574). Arithmetic. V-9 (Claim 2, item (b)): `u` is `t(x̃) > t(x_∞) + T*`, resp.
`t* > t(x_∞) + T*`. Label P. -/
theorem exists_between_param {T b t₀ u : ℝ} (hTb : T < b) (hu : t₀ + T < u) :
    ∃ b' : ℝ, T < b' ∧ b' ≤ b ∧ t₀ + b' < u := by
  refine ⟨min b (T + (u - t₀ - T) / 2), lt_min hTb (by linarith), min_le_left _ _, ?_⟩
  have := min_le_right b (T + (u - t₀ - T) / 2)
  linarith

end Bamler.MetricFlow.SmoothConvergence

end
