/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic
import RicciFlow.Geometry.RicciFlowConjugateHeat

/-!
# The heat operator and the conjugate heat operator on a Ricci flow spacetime

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1,
journal Definition 9.10: for `u ∈ C²(𝓜_{I'})` on a time slab, `I'` a non-trivial interval,
`□ u = (∂_𝔱 - Δ_{g_t}) u` and `□* u = (-∂_𝔱 - Δ_{g_t} + R_{g_t}) u`; `u` solves the heat
equation if `□ u = 0` and the conjugate heat equation if `□* u = 0`.

## Encoding

Everything is read in the product charts of the atlas (`RicciFlowSpacetime`), where `∂_𝔱 = ∂/∂s`
and `g_t = g'_s`:
- `SpacetimeChart.pullback φ u s y = u(φ(y, s))` (time first, as in `IsHeatOn`);
- `SpacetimeChart.heatOperator φ J u s y`: `∂_s` of the pullback, taken within the times
  `I'_φ ∩ J` of the slab (one-sided at closed ends, as for `u ∈ C²(𝓜_{I'})`), minus the
  Laplacian `laplacianAt (leviCivitaFamily g') s` of the Levi-Civita connection of `g'_s`
  (the operator of `IsHeatOn`);
- `SpacetimeChart.conjugateHeatOperator φ J u s y`: `-∂_s - Δ_{g'_s} + R_{g'_s}`, with
  DifferentialGeometry's scalar curvature `metricScalarAt`, the `R` of
  `IsRicciFlowOn.traceTimeDerivMetric_eq` and `IsRicciFlowOn.isConjugateHeatOn_iff` (it is
  defined in every dimension, and is `0` in dimension `0` by
  `metricScalarAt_eq_zero_of_finrank_eq_zero`);
- `IsC2OnSlab J u`: `u ∈ C²(𝓜_J)`, i.e. every pullback is `C²` on `M' × (I' ∩ J)`;
- `HeatOperatorEqOn J u f` (`□ u = f` on `𝓜_J`) and `ConjugateHeatOperatorEqOn J u f`
  (`□* u = f`): `u ∈ C²(𝓜_J)` and in every chart the chart operator equals `f`. Since the atlas
  covers `𝓜`, `f` is unique on `𝓜_J` (`HeatOperatorEqOn.eqOn`). `heatOperator J u` and
  `conjugateHeatOperator J u` are that `f` when it exists (it does for every `C²` function: the
  chart operators agree on overlaps because transitions are `∂_𝔱`-preserving isometries; this
  chart independence is not formalized);
- `SolvesHeatEquationOn J u` (`□ u = 0`) and `SolvesConjugateHeatEquationOn J u` (`□* u = 0`).

The slab `𝓜_J` is meant to have `J` a non-trivial interval, as in the paper. The definitions accept
any set `J`; at a time isolated in `I'_φ ∩ J` the time derivative within `I'_φ ∩ J` is `0`, so
there the chart operators are `-Δ u` and `-Δ u + R u`.

Links to the repository's classical equations:
- `SpacetimeChart.heatOperator_eq_zero_of_isHeatOn`: a classical solution of the heat equation in
  a chart (`IsHeatOn`, the encoding of `RegularChart` condition (4)) has `□ u = 0` at interior
  times;
- `SpacetimeChart.isConjugateHeatOn_pullback_iff`: on `[c, d] ⊆ I'_φ ∩ J`, the pullback is a
  classical solution of the conjugate heat equation of the chart's Ricci flow (`IsConjugateHeatOn`,
  the encoding of `RegularChart` condition (5)) iff it has the regularity of a classical solution
  and `□* u = 0` at the interior times (through `IsRicciFlowOn.isConjugateHeatOn_iff`);
  `SolvesConjugateHeatEquationOn.isConjugateHeatOn` is the spacetime form;
- `solvesHeatEquationOn_const`: constants solve the heat equation;
  `SpacetimeChart.conjugateHeatOperator_const`: `□* c = R c`.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry

universe u

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {τ : 𝓜 → ℝ}

namespace SpacetimeChart

/-- The pullback `v(s, y) = u(φ(y, s))` of a function on `𝓜` to a product chart (time first);
`0` at times outside `I'`. -/
def pullback (φ : SpacetimeChart I 𝓜 τ) (u : 𝓜 → ℝ) (s : ℝ) (y : φ.Carrier) : ℝ :=
  haveI := Classical.propDecidable (s ∈ φ.times)
  if hs : s ∈ φ.times then u (φ (y, ⟨s, hs⟩)) else 0

theorem pullback_of_mem (φ : SpacetimeChart I 𝓜 τ) (u : 𝓜 → ℝ) {s : ℝ} (hs : s ∈ φ.times)
    (y : φ.Carrier) : φ.pullback u s y = u (φ (y, ⟨s, hs⟩)) := by
  unfold pullback
  split_ifs
  rfl

/-- **The heat operator `□ u = (∂_𝔱 - Δ_{g_t}) u` read in the chart `φ`** at `(y, s)`, the time
derivative taken within the times `I'_φ ∩ J` of the slab `𝓜_J` (journal Definition 9.10). `J`
is meant to be a non-trivial interval; at a time isolated in `I'_φ ∩ J` the derivative within is
`0` and the value is `-Δ u`. -/
def heatOperator (φ : SpacetimeChart I 𝓜 τ) (J : Set ℝ) (u : 𝓜 → ℝ) (s : ℝ) (y : φ.Carrier) :
    ℝ :=
  derivWithin (fun r => φ.pullback u r y) (φ.times ∩ J) s -
    laplacianAt (leviCivitaFamily φ.metric) s (φ.pullback u s) y

/-- **The conjugate heat operator `□* u = (-∂_𝔱 - Δ_{g_t} + R_{g_t}) u` read in the chart `φ`** at
`(y, s)`, the time derivative taken within `I'_φ ∩ J` (journal Definition 9.10), with
DifferentialGeometry's scalar curvature `metricScalarAt` of `g'_s`. `J` is meant to be a
non-trivial interval; at a time isolated in `I'_φ ∩ J` the derivative within is `0` and the value
is `-Δ u + R u`. -/
def conjugateHeatOperator (φ : SpacetimeChart I 𝓜 τ) (J : Set ℝ) (u : 𝓜 → ℝ) (s : ℝ)
    (y : φ.Carrier) : ℝ :=
  -derivWithin (fun r => φ.pullback u r y) (φ.times ∩ J) s -
    laplacianAt (leviCivitaFamily φ.metric) s (φ.pullback u s) y +
      metricScalarAt (I := 𝓡 φ.dim) (φ.metric s) y * φ.pullback u s y

/-- A classical solution of the heat equation in a chart (`IsHeatOn` on `[c, d] ⊆ I'_φ ∩ J`, the
encoding of `RegularChart` condition (4)) has `□ u = 0` at the interior times. -/
theorem heatOperator_eq_zero_of_isHeatOn (φ : SpacetimeChart I 𝓜 τ) {J : Set ℝ} {u : 𝓜 → ℝ}
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ φ.times ∩ J)
    (hu : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) (φ.pullback u))
    {s : ℝ} (hs : s ∈ Ioo c d) (y : φ.Carrier) : φ.heatOperator J u s y = 0 := by
  have hderiv := hu.equation s (by simpa [RealTimeInterval.closed] using hs) y
  have hnhds : φ.times ∩ J ∈ 𝓝 s :=
    mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Ioo_subset_Icc_self.trans hsub)
  rw [heatOperator, (hderiv.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_of_mem_nhds hnhds)]
  simp

/-- **`□* c = R c` for a constant function**, read in a chart at a time of the slab. -/
theorem conjugateHeatOperator_const (φ : SpacetimeChart I 𝓜 τ) (J : Set ℝ) (c : ℝ) {s : ℝ}
    (hs : s ∈ φ.times ∩ J) (y : φ.Carrier) :
    φ.conjugateHeatOperator J (fun _ => c) s y =
      metricScalarAt (I := 𝓡 φ.dim) (φ.metric s) y * c := by
  have hconst : ∀ r ∈ φ.times ∩ J, φ.pullback (fun _ => c) r y = c :=
    fun r hr => φ.pullback_of_mem _ hr.1 y
  have h1 : derivWithin (fun r => φ.pullback (fun _ => c) r y) (φ.times ∩ J) s = 0 := by
    rw [derivWithin_congr hconst (hconst s hs), derivWithin_fun_const]
    rfl
  have h2 : φ.pullback (fun _ => c) s = fun _ => c := funext fun y => φ.pullback_of_mem _ hs.1 y
  rw [conjugateHeatOperator, h1, h2, laplacianAt, laplacian_const]
  ring

/-- **`□* u = 0` in a chart is the repository's conjugate heat equation.** Let
`[c, d] ⊆ I'_φ ∩ J`. The pullback of `u` is a classical solution of the conjugate heat equation of
the chart's Ricci flow on `[c, d]` (`IsConjugateHeatOn`, the encoding of `RegularChart`
condition (5)) iff it has the regularity of a classical solution (joint smoothness at open times,
joint continuity on the closed slab, smooth slices) and `□* u = 0` at every interior time. The
proof goes through `IsRicciFlowOn.isConjugateHeatOn_iff` (`(1/2) tr(∂_t g') = -R` along the
chart's Ricci flow). -/
theorem isConjugateHeatOn_pullback_iff (φ : SpacetimeChart I 𝓜 τ) {J : Set ℝ} {u : 𝓜 → ℝ}
    {c d : ℝ} (hsub : Icc c d ⊆ φ.times ∩ J) :
    IsConjugateHeatOn φ.metric c d (φ.pullback u) ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × φ.Carrier => φ.pullback u q.1 q.2) (Ioo c d ×ˢ univ) ∧
        ContinuousOn (fun q : ℝ × φ.Carrier => φ.pullback u q.1 q.2) (Icc c d ×ˢ univ) ∧
        (∀ t ∈ Icc c d, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (φ.pullback u t)) ∧
        ∀ s ∈ Ioo c d, ∀ y, φ.conjugateHeatOperator J u s y = 0 := by
  have hIoo : Ioo c d ⊆ φ.times := Ioo_subset_Icc_self.trans (hsub.trans inter_subset_left)
  have hnhds : ∀ s ∈ Ioo c d, φ.times ∩ J ∈ 𝓝 s := fun s hs =>
    mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Ioo_subset_Icc_self.trans hsub)
  rw [φ.isRicciFlowOn.isConjugateHeatOn_iff hIoo]
  constructor
  · rintro ⟨hjs, hjc, hss, heq⟩
    refine ⟨hjs, hjc, hss, fun s hs y => ?_⟩
    rw [conjugateHeatOperator,
      ((heq s hs y).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_of_mem_nhds (hnhds s hs)),
      ← laplacianAt_leviCivitaFamily]
    ring
  · rintro ⟨hjs, hjc, hss, hop⟩
    refine ⟨hjs, hjc, hss, fun s hs y => ?_⟩
    have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × φ.Carrier => φ.pullback u q.1 q.2) (s, y) :=
      hjs.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ y⟩)
    have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) ∞ (fun r : ℝ => (r, y)) s :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r => φ.pullback u r y) s :=
      hat.comp s hcurve
    have hdiff : DifferentiableAt ℝ (fun r => φ.pullback u r y) s :=
      (contMDiffAt_iff_contDiffAt.1 hcomp).differentiableAt (by simp)
    have hval := hop s hs y
    rw [conjugateHeatOperator] at hval
    have hd : deriv (fun r => φ.pullback u r y) s =
        -(sliceLaplacian φ.metric s (φ.pullback u s) y -
          metricScalarAt (φ.metric s) y * φ.pullback u s y) := by
      rw [← derivWithin_of_mem_nhds (hnhds s hs), ← laplacianAt_leviCivitaFamily]
      linarith
    exact hd ▸ hdiff.hasDerivAt

end SpacetimeChart

namespace RicciFlowSpacetime

variable (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **`u ∈ C²(𝓜_J)`** (journal Definition 9.10): in every chart of the atlas,
`(y, s) ↦ u(φ(y, s))` is `C²` on `M' × (I' ∩ J)`. `J` is meant to be a non-trivial interval. -/
def IsC2OnSlab (J : Set ℝ) (u : 𝓜 → ℝ) : Prop :=
  ∀ φ ∈ 𝓢.atlas, ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2
    (fun q : φ.Carrier × ℝ => φ.pullback u q.2 q.1) (univ ×ˢ (φ.times ∩ J))

/-- **Journal Definition 9.10: `□ u = f` on the time slab `𝓜_J`**: `u ∈ C²(𝓜_J)` and in every
chart `(∂_s - Δ_{g'_s})(u ∘ φ) = f ∘ φ` at the times of `J`. `J` is meant to be a non-trivial
interval, as in the paper; the definition accepts any `J`, and at a time isolated in `I'_φ ∩ J`
the chart operator is `-Δ u` (see `SpacetimeChart.heatOperator`). -/
def HeatOperatorEqOn (J : Set ℝ) (u f : 𝓜 → ℝ) : Prop :=
  𝓢.IsC2OnSlab J u ∧ ∀ φ ∈ 𝓢.atlas, ∀ (y : φ.Carrier) (s : φ.times), (s : ℝ) ∈ J →
    φ.heatOperator J u s y = f (φ (y, s))

/-- **Journal Definition 9.10: `□* u = f` on the time slab `𝓜_J`**: `u ∈ C²(𝓜_J)` and in every
chart `(-∂_s - Δ_{g'_s} + R_{g'_s})(u ∘ φ) = f ∘ φ` at the times of `J`, with `R = metricScalarAt`.
`J` is meant to be a non-trivial interval, as in the paper; the definition accepts any `J`, and at
a time isolated in `I'_φ ∩ J` the chart operator is `-Δ u + R u`. -/
def ConjugateHeatOperatorEqOn (J : Set ℝ) (u f : 𝓜 → ℝ) : Prop :=
  𝓢.IsC2OnSlab J u ∧ ∀ φ ∈ 𝓢.atlas, ∀ (y : φ.Carrier) (s : φ.times), (s : ℝ) ∈ J →
    φ.conjugateHeatOperator J u s y = f (φ (y, s))

/-- **Journal Definition 9.10: the heat equation** `□ u = 0` on `𝓜_J` (`J` meant to be a
non-trivial interval; see `HeatOperatorEqOn`). -/
def SolvesHeatEquationOn (J : Set ℝ) (u : 𝓜 → ℝ) : Prop :=
  𝓢.HeatOperatorEqOn J u 0

/-- **Journal Definition 9.10: the conjugate heat equation** `□* u = 0` on `𝓜_J` (`J` meant to be
a non-trivial interval; see `ConjugateHeatOperatorEqOn`). In a chart it is the repository's
conjugate heat equation `IsConjugateHeatOn` (`SolvesConjugateHeatEquationOn.isConjugateHeatOn`,
`SpacetimeChart.isConjugateHeatOn_pullback_iff`). -/
def SolvesConjugateHeatEquationOn (J : Set ℝ) (u : 𝓜 → ℝ) : Prop :=
  𝓢.ConjugateHeatOperatorEqOn J u 0

/-- **Constants solve the heat equation** on every time slab. -/
theorem solvesHeatEquationOn_const (J : Set ℝ) (c : ℝ) :
    𝓢.SolvesHeatEquationOn J fun _ => c := by
  refine ⟨fun φ _ => ?_, fun φ _ y s hsJ => ?_⟩
  · refine (contMDiffOn_const (I := (𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (c := c)).congr
      fun q hq => ?_
    exact φ.pullback_of_mem _ hq.2.1 q.1
  · have hconst : ∀ r ∈ φ.times ∩ J, φ.pullback (fun _ => c) r y = c :=
      fun r hr => φ.pullback_of_mem _ hr.1 y
    have h1 : derivWithin (fun r => φ.pullback (fun _ => c) r y) (φ.times ∩ J) s = 0 := by
      rw [derivWithin_congr hconst (hconst s ⟨s.2, hsJ⟩), derivWithin_fun_const]
      rfl
    have h2 : φ.pullback (fun _ => c) s = fun _ => c := funext fun y => φ.pullback_of_mem _ s.2 y
    rw [SpacetimeChart.heatOperator, h1, h2, laplacianAt, laplacian_const]
    simp

variable {𝓢}

/-- `□ u` is determined on `𝓜_J`: two right-hand sides agree on the slab. -/
theorem HeatOperatorEqOn.eqOn {J : Set ℝ} {u f f' : 𝓜 → ℝ} (h : 𝓢.HeatOperatorEqOn J u f)
    (h' : 𝓢.HeatOperatorEqOn J u f') : EqOn f f' (𝓢.slab J) := by
  intro x hx
  obtain ⟨p, hp⟩ := 𝓢.mem_range_chartAt x
  have hpJ : (p.2 : ℝ) ∈ J := (𝓢.chartAt x).time_eq_of_apply_eq hp ▸ hx
  rw [← hp, ← h.2 _ (𝓢.chartAt_mem_atlas x) p.1 p.2 hpJ,
    ← h'.2 _ (𝓢.chartAt_mem_atlas x) p.1 p.2 hpJ]

/-- `□* u` is determined on `𝓜_J`: two right-hand sides agree on the slab. -/
theorem ConjugateHeatOperatorEqOn.eqOn {J : Set ℝ} {u f f' : 𝓜 → ℝ}
    (h : 𝓢.ConjugateHeatOperatorEqOn J u f) (h' : 𝓢.ConjugateHeatOperatorEqOn J u f') :
    EqOn f f' (𝓢.slab J) := by
  intro x hx
  obtain ⟨p, hp⟩ := 𝓢.mem_range_chartAt x
  have hpJ : (p.2 : ℝ) ∈ J := (𝓢.chartAt x).time_eq_of_apply_eq hp ▸ hx
  rw [← hp, ← h.2 _ (𝓢.chartAt_mem_atlas x) p.1 p.2 hpJ,
    ← h'.2 _ (𝓢.chartAt_mem_atlas x) p.1 p.2 hpJ]

/-- **`□* u = 0` gives the repository's conjugate heat equation in each chart.** If `□* u = 0` on
`𝓜_J` and the pullback of `u` to a chart of the atlas has the regularity of a classical solution
on `[c, d] ⊆ I'_φ ∩ J`, then it is a classical solution there of the conjugate heat equation of
the chart's Ricci flow (`IsConjugateHeatOn`, the encoding of `RegularChart` condition (5)). -/
theorem SolvesConjugateHeatEquationOn.isConjugateHeatOn {J : Set ℝ} {u : 𝓜 → ℝ}
    (h : 𝓢.SolvesConjugateHeatEquationOn J u) {φ : SpacetimeChart I 𝓜 𝓢.time}
    (hφ : φ ∈ 𝓢.atlas) {c d : ℝ} (hsub : Icc c d ⊆ φ.times ∩ J)
    (hjs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × φ.Carrier => φ.pullback u q.1 q.2) (Ioo c d ×ˢ univ))
    (hjc : ContinuousOn (fun q : ℝ × φ.Carrier => φ.pullback u q.1 q.2) (Icc c d ×ˢ univ))
    (hss : ∀ t ∈ Icc c d, ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (φ.pullback u t)) :
    IsConjugateHeatOn φ.metric c d (φ.pullback u) :=
  (φ.isConjugateHeatOn_pullback_iff hsub).2 ⟨hjs, hjc, hss, fun s hs y =>
    h.2 φ hφ y ⟨s, (hsub (Ioo_subset_Icc_self hs)).1⟩ (hsub (Ioo_subset_Icc_self hs)).2⟩

variable (𝓢)

/-- **Journal Definition 9.10: the function `□ u` on `𝓜_J`**, when `□ u = f` for some `f`
(otherwise `0`); it is that `f` on the slab (`HeatOperatorEqOn.heatOperator_eqOn`). -/
def heatOperator (J : Set ℝ) (u : 𝓜 → ℝ) : 𝓜 → ℝ :=
  haveI := Classical.propDecidable (∃ f, 𝓢.HeatOperatorEqOn J u f)
  if h : ∃ f, 𝓢.HeatOperatorEqOn J u f then h.choose else 0

/-- **Journal Definition 9.10: the function `□* u` on `𝓜_J`**, when `□* u = f` for some `f`
(otherwise `0`); it is that `f` on the slab. -/
def conjugateHeatOperator (J : Set ℝ) (u : 𝓜 → ℝ) : 𝓜 → ℝ :=
  haveI := Classical.propDecidable (∃ f, 𝓢.ConjugateHeatOperatorEqOn J u f)
  if h : ∃ f, 𝓢.ConjugateHeatOperatorEqOn J u f then h.choose else 0

variable {𝓢}

theorem HeatOperatorEqOn.heatOperator_eqOn {J : Set ℝ} {u f : 𝓜 → ℝ}
    (h : 𝓢.HeatOperatorEqOn J u f) : EqOn (𝓢.heatOperator J u) f (𝓢.slab J) := by
  have hex : ∃ f, 𝓢.HeatOperatorEqOn J u f := ⟨f, h⟩
  have hspec := hex.choose_spec
  intro x hx
  unfold heatOperator
  split_ifs
  exact hspec.eqOn h hx

theorem ConjugateHeatOperatorEqOn.conjugateHeatOperator_eqOn {J : Set ℝ} {u f : 𝓜 → ℝ}
    (h : 𝓢.ConjugateHeatOperatorEqOn J u f) :
    EqOn (𝓢.conjugateHeatOperator J u) f (𝓢.slab J) := by
  have hex : ∃ f, 𝓢.ConjugateHeatOperatorEqOn J u f := ⟨f, h⟩
  have hspec := hex.choose_spec
  intro x hx
  unfold conjugateHeatOperator
  split_ifs
  exact hspec.eqOn h hx

end RicciFlowSpacetime

end RicciFlow.Geometry

end
