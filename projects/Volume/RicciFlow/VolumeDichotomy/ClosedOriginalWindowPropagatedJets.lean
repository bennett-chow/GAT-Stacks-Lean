/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowEvolvedCompactness
import RicciFlow.VolumeDichotomy.ClosedLineVaryingSeedBound
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # Smooth heat propagation between two prescribed original comparison charts -/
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
/-- The actual limit transition kernel, integrated against an earlier smooth
compact seed, is a smooth spacetime function on each later chart interior.
The two charts may be distinct. Their maps retain the same physical rows. -/
theorem original_window_propagated_seed_jets {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    ∃ o : ℕ, ∀ s (hs : s ∈ interior K.lim.times), ∀ (W : Opens K.lim.Carrier) (w : W),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∃ c : RegularSliceComparison (K.lim.metric s) w.val (fun i => P.metric i s)
          (P.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.domain = W ∧ c.seq = (fun i => σ (i + o)) ∧
        (∀ i, ∃ hi : s ∈ (K.chart (i + o)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (i + o)).slice ⟨s, hi⟩ (K.toCarrier (i + o) y.val)).val) ∧
        ∀ (B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅) (W' : Opens B.lim.Carrier) [Nonempty W'] [SigmaCompactSpace W']
          {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < h →
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ (ψ : ℕ → c.domain → ℝ) (ψ₀ : c.domain → ℝ)
            (C : Set c.domain), IsCompact C →
          (∀ᶠ i in atTop, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (ψ i)) →
          (∀ᶠ i in atTop, ∀ y ∉ C, ψ i y = 0) → TendstoLocallyUniformly ψ ψ₀ atTop →
          let H i := heatKernelOverOfLocallySmooth (P.metric (c.seq i)) ordConnected_Icc
            (P.ricciFlow (c.seq i)).locallySmooth
          let F i := pullFun (B.chart (i+o)) (B.toCarrier (i+o)) (fun z =>
            kernelEvolution (P.metric (c.seq i)) (H i) s ((c.embed i).extend (ψ i) 0) z.time
              z.point.val)
          let D := Ioo l r ×ˢ (W' : Set B.lim.Carrier)
          let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin B.lim.dim))))
          let v (z : ℝ × B.lim.Carrier) := if ht : z.1 ∈ B.lim.times then
            ∫ y in C, (R none).flow.regularPartHeatKernel
              (B.lim.toSpaceTime (z.2, ⟨z.1, ht⟩))
              (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩)) * ψ₀ y
                ∂regularChartOpenVolume K.lim s c.domain
            else 0
          ∃ (κ : ℕ → ℕ) (u : ℝ × B.lim.Carrier → ℝ), StrictMono κ ∧ EqOn u v D ∧
            ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim)) 𝓘(ℝ) ∞ u D ∧
            TendstoLocallyUniformlyOn (fun i => F (κ i)) u atTop D ∧
            (∀ c' : OpenPartialHomeomorph (ℝ × B.lim.Carrier) (ℝ × V),
              ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (𝓡 B.lim.dim)) ∞ c'.symm c'.target →
                MapCInfConvergenceOnCompacts (c'.target ∩ c'.symm ⁻¹' D)
                  (fun i z => F (κ i) (c'.symm z)) (fun z => u (c'.symm z))) ∧
            ∀ t ∈ Ioo l r, ∀ x : W', let g := (B.lim.metric t).restrictOpen W'
              HasDerivAt (fun q => u (q, x.val)) (laplacian (LeviCivita g) g (fun y : W' =>
                u (t, y.val)) x) t := by
  classical
  intro R
  obtain ⟨o, ho⟩ := P.original_window_compact_heat_evolution hbh htimes σ hσ K
  refine ⟨o, ?_⟩
  intro s hs W w τ μ
  obtain ⟨c, hW, hseq, hemb, heat⟩ := ho s hs W w
  refine ⟨c, hW, hseq, hemb, ?_⟩
  intro B W' hne hsig l₀ r₀ l r hl hr hlr hsl hrh hwide ψ ψ₀ C hcompact hψ hsupp hlim H F D V v
  let add (i : ℕ) := i + o
  have hadd : StrictMono add := fun _ _ h => Nat.add_lt_add_right h o
  let σ' := σ ∘ add
  have hσ' := hσ.comp hadd
  let A := (B.comp hadd).ofMapMap
  let W₁ : Opens A.lim.Carrier := W'
  let : Nonempty W₁ := hne
  let : SigmaCompactSpace W₁ := hsig
  let seed (i : ℕ) := (c.embed i).extend (ψ i) 0
  obtain ⟨B₀, _, hseed⟩ := closedLine_varying_extended_seeds_bounded c.embed c.localDiffeo
    c.injective ψ ψ₀ hψ hcompact hsupp hlim
  obtain ⟨κ, u, hκ, hu, hval, hjets, hheat⟩ :=
    P.exists_smooth_evolved_seed_on_original_window hbh htimes σ' hσ' A W₁ hl hr hlr hwide
      hsl hrh seed B₀ hseed
  let ev (n : ℕ) (f : N → ℝ) := kernelEvolution (P.metric n)
    (heatKernelOverOfLocallySmooth (P.metric n) ordConnected_Icc (P.ricciFlow n).locallySmooth) s f
  have eF (i : ℕ) : F i = pullFun (A.chart i) (A.toCarrier i) (fun z =>
      ev (σ' i) (seed i) z.time z.point.val) := by
    funext z
    change pullFun (A.chart i) (A.toCarrier i) (fun q =>
      ev (c.seq i) (seed i) q.time q.point.val) z = _
    exact congrArg (fun n => pullFun (A.chart i) (A.toCarrier i)
      (fun q => ev n (seed i) q.time q.point.val) z) (congrFun hseq i)
  refine ⟨κ, u, hκ, ?_, hu, ?_, ?_, hheat⟩
  case refine_2 =>
    simp_rw [eF]
    exact hval
  case refine_3 =>
    simp_rw [eF]
    exact hjets
  intro z hz
  have ht : z.1 ∈ B.lim.times :=
    hwide ⟨hl.1.trans hz.1.1, hz.1.2.trans hr.2⟩
  have htime : z.1 ∈ Ioo a b := (htimes none).le (B.lim.times_subset ht)
  let T (i : ℕ) : (R (some i)).times := ⟨z.1, (htimes _).ge htime⟩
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
  have hstage := (hadd.comp hκ).tendsto_atTop.eventually B.eventually_embedding
  symm
  apply tendsto_nhds_unique ?_ (hval.tendsto_at hz)
  simp only [v, dite_eq_left ht]
  apply (hv.comp hκ.tendsto_atTop).congr'
  filter_upwards [hstage] with i hi
  have hm : z.1 ∈ (B.chart (κ i + o)).times := hi.1 ht
  have hA : z.1 ∈ (A.chart (κ i)).times := hm
  have hsx : xs (κ i + o) =
      (B.chart (κ i + o)).toSpaceTime (B.toCarrier (κ i + o) z.2, ⟨z.1,hm⟩) :=
    dite_eq_left hm
  dsimp only [Function.comp_apply]
  rw [hsx]
  change ev (c.seq (κ i)) (seed (κ i)) z.1 _ =
    pullFun (A.chart (κ i)) (A.toCarrier (κ i))
      (fun q => ev (σ' (κ i)) (seed (κ i)) q.time q.point.val) z
  apply Eq.trans _ (dite_eq_left hA).symm
  exact congrArg (fun n => ev n (seed (κ i)) z.1
    (((B.chart (κ i + o)).slice ⟨z.1,hm⟩ (B.toCarrier (κ i + o) z.2)).val)) (congrFun hseq (κ i))


end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
