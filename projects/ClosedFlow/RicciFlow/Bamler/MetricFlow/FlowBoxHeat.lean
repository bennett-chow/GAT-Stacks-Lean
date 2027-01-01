/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowBoxLocalRep
import RicciFlow.Geometry.Operator.HeatLocalIsometry

/-!
# Condition (4) of a regular chart for a locally represented pre-chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11(4) and the proof of Theorem 9.12 ("any inclusion map of a product domain on `R`
satisfies the properties of Definition 9.11"). Lane FB-7 of the flow-box plan.

Let `(M', T, g', σ)` be a pre-chart which near every point `y₀ ∈ M'` and time `r₀ ∈ T` is a
regular chart `ψ` read through a time-independent isometric local diffeomorphism `θ`
(`FlowBoxLocalRep`). Then uniformly bounded heat flows over left-open subintervals of `T` pull
back to classical solutions of the heat equation of `g'`: the pre-chart satisfies condition (4)
of Definition 9.11, in exactly the form of the field `RegularChart.heat`.

## Main results

- `exists_Icc_window_of_mem_nhdsWithin`: inside a relative time neighbourhood `J₀ ∈ 𝓝[T] r₀` of a
  time `r₀` of `[c, d] ⊆ J ⊆ T`, there is a closed window `[c', d'] ⊆ J ∩ J₀` which is a
  neighbourhood of `r₀` relative to `[c, d]`, together with times of `J ∩ J₀` before `c'` and
  after `d'` whenever `J` has such times. It is shared with lane FB-8
  (`Bamler.MetricFlow.FlowBoxConjugatePDE`).
- `flowBox_heat`: **Definition 9.11(4) for a locally represented pre-chart.**

## Proof

The heat equation is local in space and time (`isHeatOn_iff_locally`). Near `(y₀, r₀)`, the
pull-back of the heat flow by the chart `ψ` solves the heat equation of `ψ`
(`RegularChart.isHeatOn_of_heatFlow`, over the time window `[c', d']`, with an earlier time of
`J ∩ J₀`), transfers along `θ` (`IsHeatWithin.comp`), and agrees with `v` on `[c', d'] × U`
(`IsFlowBoxLocalRep.slice_eq`). No Ricci flow hypothesis on `g'` is needed.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **A time window inside a relative neighbourhood.** Let `[c, d] ⊆ J ⊆ T` with `J` an interval,
`r₀ ∈ [c, d]` and `J₀ ∈ 𝓝[T] r₀`. Some closed window `[c', d'] ⊆ J ∩ J₀`, `c' ≤ d'`, is a
neighbourhood of `r₀` relative to `[c, d]`; if `J` has a time before `c'` (after `d'`), then so
does `J ∩ J₀`. -/
theorem exists_Icc_window_of_mem_nhdsWithin {T J J₀ : Set ℝ} (hJ : J ⊆ T) (hJc : J.OrdConnected)
    {c d r₀ : ℝ} (hc : c ∈ J) (hd : d ∈ J) (hr₀ : r₀ ∈ Icc c d) (hJ₀ : J₀ ∈ 𝓝[T] r₀) :
    ∃ c' d' : ℝ, c' ≤ d' ∧ Icc c' d' ∈ 𝓝[Icc c d] r₀ ∧ Icc c' d' ⊆ J ∩ J₀ ∧
      ((∃ s ∈ J, s < c') → ∃ s ∈ J ∩ J₀, s < c') ∧
      ((∃ s ∈ J, d' < s) → ∃ s ∈ J ∩ J₀, d' < s) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hJ₀
  have hmem : ∀ t ∈ J, r₀ - ε < t → t < r₀ + ε → t ∈ J ∩ J₀ := fun t ht h₁ h₂ =>
    ⟨ht, hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hJ ht⟩⟩
  have hIcc : ∀ t, c ≤ t → t ≤ d → t ∈ J := fun t h₁ h₂ => hJc.out hc hd ⟨h₁, h₂⟩
  obtain ⟨c', hc₁, hc₂, hc₃, hc₄⟩ : ∃ c' : ℝ, c ≤ c' ∧ r₀ - ε / 2 ≤ c' ∧ c' ≤ r₀ ∧
      ∀ t, c ≤ t → r₀ - ε / 2 ≤ t → c' ≤ t :=
    ⟨max c (r₀ - ε / 2), le_max_left _ _, le_max_right _ _, max_le hr₀.1 (by linarith),
      fun _ h₁ h₂ => max_le h₁ h₂⟩
  obtain ⟨d', hd₁, hd₂, hd₃, hd₄⟩ : ∃ d' : ℝ, d' ≤ d ∧ d' ≤ r₀ + ε / 2 ∧ r₀ ≤ d' ∧
      ∀ t, t ≤ d → t ≤ r₀ + ε / 2 → t ≤ d' :=
    ⟨min d (r₀ + ε / 2), min_le_left _ _, min_le_right _ _, le_min hr₀.2 (by linarith),
      fun _ h₁ h₂ => le_min h₁ h₂⟩
  have hc'J : c' ∈ J := hIcc c' hc₁ (hc₃.trans hr₀.2)
  have hd'J : d' ∈ J := hIcc d' (hr₀.1.trans hd₃) hd₁
  refine ⟨c', d', hc₃.trans hd₃, ?_, fun t ht => hmem t (hIcc t (hc₁.trans ht.1) (ht.2.trans hd₁))
    (by linarith [ht.1]) (by linarith [ht.2]), ?_, ?_⟩
  · refine Filter.mem_of_superset (inter_mem_nhdsWithin (Icc c d)
      (Icc_mem_nhds (a := r₀ - ε / 2) (b := r₀ + ε / 2) (by linarith) (by linarith))) ?_
    rintro t ⟨⟨htc, htd⟩, htl, htr⟩
    exact ⟨hc₄ t htc htl, hd₄ t htd htr⟩
  · rintro ⟨s, hs, hsc⟩
    have h₁ : s ≤ max s (c' - ε / 4) := le_max_left _ _
    have h₂ : c' - ε / 4 ≤ max s (c' - ε / 4) := le_max_right _ _
    have h₃ : max s (c' - ε / 4) < c' := max_lt hsc (by linarith)
    exact ⟨_, hmem _ (hJc.out hs hc'J ⟨h₁, h₃.le⟩) (by linarith) (by linarith), h₃⟩
  · rintro ⟨s, hs, hds⟩
    have h₁ : min s (d' + ε / 4) ≤ s := min_le_left _ _
    have h₂ : min s (d' + ε / 4) ≤ d' + ε / 4 := min_le_right _ _
    have h₃ : d' < min s (d' + ε / 4) := lt_min hds (by linarith)
    exact ⟨_, hmem _ (hJc.out hd'J hs ⟨h₃.le, h₁⟩) (by linarith) (by linarith), h₃⟩

variable {I : Set ℝ} {F : MetricFlow.{u} I}
  {n : ℕ} {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] [T2Space M'] {T : Set ℝ} {hTI : T ⊆ I}
  {g' : ℝ → SmoothRiemannianMetric (𝓡 n) M'} {σ : ∀ r : T, M' → F.Slice ⟨r, hTI r.2⟩}

/-- **Definition 9.11(4) for a locally represented pre-chart** (lane FB-7). If the pre-chart
`(M', T, g', σ)` is near every point and time a regular chart read through a time-independent
isometric local diffeomorphism (`FlowBoxLocalRep`), then for every left-open interval `J ⊆ T` and
every uniformly bounded heat flow `u` on `𝒳` over `J`, every family `v` with `v_t = u_t ∘ σ_t` for
`t ∈ J` solves the heat equation of `g'` classically on every `[c, d] ⊆ J`. The statement is
the field `RegularChart.heat` for the data `(M', T, g', σ)`. -/
theorem flowBox_heat (hrep : ∀ r ∈ T, ∀ y : M', FlowBoxLocalRep hTI g' σ y r) :
    ∀ (J : Set ℝ) (hJ : J ⊆ T), J.OrdConnected → (∀ t ∈ J, ∃ s ∈ J, s < t) →
      ∀ u : (F.restrict (hJ.trans hTI)).HeatFlow, (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) →
      ∀ v : ℝ → M' → ℝ,
        (∀ (t : ℝ) (ht : t ∈ J) (y : M'), v t y = u.value ⟨t, ht⟩ (σ ⟨t, hJ ht⟩ y)) →
        ∀ c ∈ J, ∀ d ∈ J, ∀ hcd : c ≤ d,
          IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g') v := by
  classical
  intro J hJ hJc hJl u hu v hv c hc d hd hcd
  refine (isHeatOn_iff_locally hcd).2 fun r₀ hr₀ y₀ => ?_
  obtain ⟨ψ, θ, U, J₀, hy₀, hJ₀, h⟩ := hrep r₀ (hJ (hJc.out hc hd hr₀)) y₀
  obtain ⟨c', d', hc'd', hnhds, hsub, hleft, -⟩ :=
    exists_Icc_window_of_mem_nhdsWithin hJ hJc hc hd hr₀ hJ₀
  have hψ : ∀ {t : ℝ}, t ∈ J₀ → t ∈ ψ.times := fun ht =>
    ψ.openTimes_subset (h.subset_openTimes ht)
  obtain ⟨s, ⟨hsJ, hsJ₀⟩, hsc'⟩ := hleft (hJl c' (hsub ⟨le_rfl, hc'd'⟩).1)
  have hd' := hsub ⟨hc'd', le_rfl⟩
  have hw := ψ.isHeatOn_of_heatFlow (hJ.trans hTI) hJc u hu
    (fun r p => if hr : r ∈ J ∧ r ∈ ψ.times then u.value ⟨r, hr.1⟩ (ψ.slice ⟨r, hr.2⟩ p) else 0)
    (fun t ht ht' y => dite_eq_left ⟨ht, ht'⟩) hsJ (hψ hsJ₀) hsc' hd'.1 (hψ hd'.2) hc'd'
  refine ⟨c', d', U, hnhds, h.isOpen.mem_nhds hy₀,
    ((IsHeatOn.isHeatWithin hw univ).comp isOpen_univ h.isOpen h.isLocalDiffeomorphOn
      (mapsTo_univ _ _) fun r hr a ha => h.inner_eq r (hsub (Ioo_subset_Icc_self hr)).2 a ha)
      |>.congr h.isOpen fun t ht y hy => ?_⟩
  obtain ⟨htJ, htJ₀⟩ := hsub ht
  change (if hr : t ∈ J ∧ t ∈ ψ.times then
    u.value ⟨t, hr.1⟩ (ψ.slice ⟨t, hr.2⟩ (θ y)) else 0) = v t y
  rw [dite_eq_left ⟨htJ, hψ htJ₀⟩, hv t htJ y, h.slice_eq (hJ htJ) (hψ htJ₀) htJ₀ hy]

end Bamler.MetricFlow

end
