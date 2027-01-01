/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactHeatTest
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientEvolvedJets
import RicciFlow.VolumeDichotomy.ClosedLineVaryingSeedBound
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # Smooth heat propagation across the entire strict-past comparison

The support and pole charts may belong to different time bands. Each finite row
is used on its actual time domain. All derivatives converge on the prescribed rows.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

open Classical in
/-- The heat evolutions of signed compact tests converge smoothly on any given
prescribed sequence to the integral of the actual limit transition kernel.
The later pole chart is independent of the earlier support chart. The same
rows therefore work for any collection of separately specified tests. -/
theorem original_strict_past_full_heat_jets_on_prescribed_comparison (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ s (hs : s ∈ interior K.lim.times) (w : K.lim.Carrier),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∀ c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s)
          (P.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.seq = σ ∘ θ →
        (∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val) →
        ∀ (B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
          (P.originalOpenComparison.reindex (Option.map σ)) ∅)
          (W' : Opens B.lim.Carrier) [Nonempty W'] [SigmaCompactSpace W']
          {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < h →
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ (ψ : ℕ → c.domain → ℝ) (ψ₀ : c.domain → ℝ)
            (C : Set c.domain), IsCompact C →
          (∀ᶠ i in atTop, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (ψ i)) →
          (∀ᶠ i in atTop, ∀ y ∉ C, ψ i y = 0) → TendstoLocallyUniformly ψ ψ₀ atTop →
          let H i := heatKernelOverOfLocallySmooth (P.metric (c.seq i)) ordConnected_Icc
            (P.ricciFlow (c.seq i)).locallySmooth
          let F i := pullFun (B.chart (θ i)) (B.toCarrier (θ i)) (fun z =>
            kernelEvolution (P.metric (c.seq i)) (H i) s ((c.embed i).extend (ψ i) 0) z.time
              z.point.val)
          let D := Ioo l r ×ˢ (W' : Set B.lim.Carrier)
          let v (z : ℝ × B.lim.Carrier) := if ht : z.1 ∈ B.lim.times then
            ∫ y in C, (R none).flow.regularPartHeatKernel
              (B.lim.toSpaceTime (z.2, ⟨z.1, ht⟩))
              (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩)) * ψ₀ y
                ∂regularChartOpenVolume K.lim s c.domain
            else 0
          ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim)) 𝓘(ℝ) ∞ v D ∧
            CInfLocConvergesOn (n := B.lim.dim) D F v := by
  classical
  intro R θ hθ s hs w τ μ c hseq hemb
  have heat := P.original_strict_past_heat_test_on_prescribed_comparison
    full hH σ hσ K θ hθ s hs w c hseq hemb
  intro B W' hne hsig l₀ r₀ l r hl hr hlr hsl hrh hwide ψ ψ₀ C hcompact hψ hsupp hlim H F D v
  let σ' := σ ∘ θ
  have hσ' := hσ.comp hθ
  let A := (B.comp hθ).ofMapMap
  let W₁ : Opens A.lim.Carrier := W'
  let : Nonempty W₁ := hne
  let : SigmaCompactSpace W₁ := hsig
  let seed (i : ℕ) := (c.embed i).extend (ψ i) 0
  obtain ⟨B₀, _, hseed⟩ := closedLine_varying_extended_seeds_bounded c.embed c.localDiffeo
    c.injective ψ ψ₀ hψ hcompact hsupp hlim
  let ev (n : ℕ) (f : N → ℝ) := kernelEvolution (P.metric n)
    (heatKernelOverOfLocallySmooth (P.metric n) ordConnected_Icc (P.ricciFlow n).locallySmooth) s f
  have eF (i : ℕ) : F i = pullFun (A.chart i) (A.toCarrier i) (fun z =>
      ev (σ' i) (seed i) z.time z.point.val) := by
    funext z
    change pullFun (A.chart i) (A.toCarrier i) (fun q =>
      ev (c.seq i) (seed i) q.time q.point.val) z = _
    exact congrArg (fun n => pullFun (A.chart i) (A.toCarrier i)
      (fun q => ev n (seed i) q.time q.point.val) z) (congrFun hseq i)
  have hval (z : ℝ × B.lim.Carrier) (hz : z ∈ D) :
      Tendsto (fun i => F i z) atTop (𝓝 (v z)) := by
    have ht : z.1 ∈ B.lim.times :=
      hwide ⟨hl.1.trans hz.1.1, hz.1.2.trans hr.2⟩
    let T (i : ℕ) : (R (some i)).times := ⟨-1 / 2, by
      apply (P.originalOpenPairs_times full (some (σ i))).ge
      change -((P.depth (σ i) : ℝ) + 1) < -1 / 2 ∧ -1 / 2 < h
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (P.depth (σ i))]⟩
    let X := B.lim.toSpaceTime (z.2, ⟨z.1, ht⟩)
    let xs (i : ℕ) : (R (some i)).flow.SpaceTime :=
      if hi : z.1 ∈ (B.chart i).times then
        (B.chart i).toSpaceTime (B.toCarrier i z.2, ⟨z.1, hi⟩)
      else ⟨T i, Classical.choice ((R (some i)).conjugate.probability (T i)).nonempty⟩
    have hx := (B.convergesIff_self z.2 ⟨z.1, ht⟩ xs).mpr
      ⟨fun _ => (z.2, z.1), B.eventually_embedding.mono (fun i hi =>
        ⟨hi.1 ht, ht, by simp only [xs, dite_eq_left (hi.1 ht)]⟩), tendsto_const_nhds⟩
    have hv := heat X xs ∅ hx (hsl.trans_lt (hl.1.trans hz.1.1)) ψ ψ₀ C hcompact
      (hψ.mono fun _ hn => hn.continuous) hlim hsupp
    simp only [v, dite_eq_left ht]
    apply hv.congr'
    filter_upwards [hθ.tendsto_atTop.eventually B.eventually_embedding] with i hi
    have hm : z.1 ∈ (B.chart (θ i)).times := hi.1 ht
    have hsx : xs (θ i) =
        (B.chart (θ i)).toSpaceTime (B.toCarrier (θ i) z.2, ⟨z.1,hm⟩) :=
      dite_eq_left hm
    rw [hsx]
    have hp : F i z = ev (c.seq i) (seed i) z.1
        (((B.chart (θ i)).slice ⟨z.1,hm⟩ (B.toCarrier (θ i) z.2)).val) := dite_eq_left hm
    exact hp.symm
  let F' (i : ℕ) := pullFun (A.chart i) (A.toCarrier i) (fun z =>
    ev (σ' i) (seed i) z.time z.point.val)
  have he : F = F' := funext eF
  rw [he] at hval ⊢
  refine ⟨?_, P.original_strict_past_evolved_seed_jets_of_values full hH σ' hσ' A W₁ hl hr hlr
    hwide hsl hrh seed B₀ hseed v hval⟩
  obtain ⟨κ, u, hκ, hu, hconv, _, _⟩ :=
    P.exists_smooth_evolved_seed_on_original_strict_past full hH σ' hσ' A W₁ hl hr hlr hwide
      hsl hrh seed B₀ hseed
  exact hu.congr fun z hz => tendsto_nhds_unique
    ((hval z hz).comp hκ.tendsto_atTop) (hconv.tendsto_at hz)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
