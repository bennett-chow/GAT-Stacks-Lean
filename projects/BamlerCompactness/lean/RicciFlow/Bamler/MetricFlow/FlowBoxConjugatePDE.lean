/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxHeat

/-!
# The conjugate heat equation for a locally represented pre-chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11(5) and the proof of Theorem 9.12 ("any inclusion map of a product domain on `R`
satisfies the properties of Definition 9.11"). The PDE clause of lane FB-8 of the flow-box plan.

Let `(M', T, g', σ)` be a pre-chart which near every point `y₀ ∈ M'` and time `r₀ ∈ T` is a
regular chart `ψ` read through a time-independent isometric local diffeomorphism `θ`
(`FlowBoxLocalRep`). A function `D` on space-time is read by the pre-chart as
`(r, y) ↦ D(r, σ_r y)` and by a regular chart `ψ` as `(r, p) ↦ D(ψ(p, r))` (both `0` off the
respective times). If every chart read of `D` solves the conjugate heat equation of the chart on
the closed windows of a right-open interval `J ⊆ T` (inside the relatively open times of the
chart, with a later time), then the pre-chart read of `D` solves the conjugate heat equation of
`g'` on every `[c, d] ⊆ J`.

## Main results

- `isConjugateHeatOn_flowBoxRead`: **the PDE clause of Definition 9.11(5) for a locally
  represented pre-chart**, for a generic space-time function `D`.

## Proof

The conjugate heat equation is local in space and time (`isConjugateHeatOn_iff_locally`). Near
`(y₀, r₀)`, take a time window `[c', d'] ⊆ J ∩ J₀` with a later time of `J ∩ J₀`
(`exists_Icc_window_of_mem_nhdsWithin`). The chart read of `D` solves the conjugate heat equation
of the Ricci flow `ψ` on `[c', d']`, transfers along `θ`
(`IsConjugateHeatOn.isConjugateHeatWithin_comp`; the trace term is natural since `ψ` is a Ricci
flow, and no Ricci flow hypothesis on `g'` is needed), and agrees with the pre-chart read on
`[c', d'] × U` (`IsFlowBoxLocalRep.mk_slice_eq`).
-/

open Set Filter Topology
open DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}
  {n : ℕ} {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] [T2Space M'] {T : Set ℝ} {hTI : T ⊆ I}
  {g' : ℝ → SmoothRiemannianMetric (𝓡 n) M'} {σ : ∀ r : T, M' → F.Slice ⟨r, hTI r.2⟩}

open scoped Classical in
/-- **The conjugate heat equation for a locally represented pre-chart** (the PDE clause of
Definition 9.11(5), lane FB-8). Let the pre-chart `(M', T, g', σ)` be near every point and time a
regular chart read through a time-independent isometric local diffeomorphism
(`FlowBoxLocalRep`), `J ⊆ T` a right-open interval and `D` a function on space-time. If, for
every regular chart `ψ` and every window `[c', d'] ⊆ J` of relatively open times of `ψ` with a
later such time, the chart read `(r, p) ↦ D(ψ(p, r))` solves the conjugate heat equation of `ψ`
on `[c', d']`, then the pre-chart read `(r, y) ↦ D(r, σ_r y)` solves the conjugate heat equation
of `g'` on every `[c, d] ⊆ J` (vacuously if `d < c`, so `c ≤ d` is not assumed). -/
theorem isConjugateHeatOn_flowBoxRead
    (hrep : ∀ r ∈ T, ∀ y : M', FlowBoxLocalRep hTI g' σ y r) {J : Set ℝ} (hJ : J ⊆ T)
    (hJc : J.OrdConnected) (hJr : ∀ s ∈ J, ∃ t ∈ J, s < t) (D : F.SpaceTime → ℝ)
    (hD : ∀ (ψ : F.RegularChart) (c' d' : ℝ), c' ∈ J → c' ∈ ψ.openTimes → d' ∈ J →
      d' ∈ ψ.openTimes → (∃ r ∈ J, r ∈ ψ.openTimes ∧ d' < r) → c' ≤ d' →
      IsConjugateHeatOn ψ.metric c' d'
        (fun r p => if hr : r ∈ ψ.times then D (ψ.toSpaceTime (p, ⟨r, hr⟩)) else 0))
    {c d : ℝ} (hc : c ∈ J) (hd : d ∈ J) :
    IsConjugateHeatOn g' c d
      (fun r y => if hr : r ∈ T then D ⟨⟨r, hTI hr⟩, σ ⟨r, hr⟩ y⟩ else 0) := by
  refine isConjugateHeatOn_iff_locally.2 fun r₀ hr₀ y₀ => ?_
  obtain ⟨ψ, θ, U, J₀, hy₀, hJ₀, h⟩ := hrep r₀ (hJ (hJc.out hc hd hr₀)) y₀
  obtain ⟨c', d', hc'd', hnhds, hsub, -, hright⟩ :=
    exists_Icc_window_of_mem_nhdsWithin hJ hJc hc hd hr₀ hJ₀
  have hc' := hsub ⟨le_rfl, hc'd'⟩
  have hd' := hsub ⟨hc'd', le_rfl⟩
  obtain ⟨r, ⟨hrJ, hrJ₀⟩, hd'r⟩ := hright (hJr d' hd'.1)
  have hψ : ∀ {t : ℝ}, t ∈ J₀ → t ∈ ψ.times := fun ht =>
    ψ.openTimes_subset (h.subset_openTimes ht)
  have hW := (hD ψ c' d' hc'.1 (h.subset_openTimes hc'.2) hd'.1 (h.subset_openTimes hd'.2)
    ⟨r, hrJ, h.subset_openTimes hrJ₀, hd'r⟩ hc'd').isConjugateHeatWithin_comp ψ.isRicciFlowOn
    (fun t ht => hψ (hsub (Ioo_subset_Icc_self ht)).2) h.isOpen h.isLocalDiffeomorphOn
    fun t ht a ha => h.inner_eq t (hsub (Ioo_subset_Icc_self ht)).2 a ha
  refine ⟨c', d', U, hnhds, h.isOpen.mem_nhds hy₀, hW.congr h.isOpen fun t ht y hy => ?_⟩
  obtain ⟨htJ, htJ₀⟩ := hsub ht
  change (if hr : t ∈ ψ.times then D (ψ.toSpaceTime (θ y, ⟨t, hr⟩)) else 0) =
    if hr : t ∈ T then D ⟨⟨t, hTI hr⟩, σ ⟨t, hr⟩ y⟩ else 0
  rw [dite_eq_left (hψ htJ₀), dite_eq_left (hJ htJ),
    h.mk_slice_eq t (hJ htJ) (hψ htJ₀) htJ₀ y hy]

end Bamler.MetricFlow

end
