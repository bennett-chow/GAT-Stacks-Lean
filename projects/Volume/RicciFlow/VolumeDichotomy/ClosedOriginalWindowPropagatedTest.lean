/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPropagatedJets

/-! # Smooth heat propagation between two prescribed original comparison charts -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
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
theorem original_window_propagated_compact_seed_smooth {a b : ℝ} (hbh : b ≤ h)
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
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ ψ : c.domain → ℝ,
          ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
          let v (z : ℝ × B.lim.Carrier) := if ht : z.1 ∈ B.lim.times then
            ∫ y in tsupport ψ, (R none).flow.regularPartHeatKernel
              (B.lim.toSpaceTime (z.2, ⟨z.1, ht⟩))
              (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩)) * ψ y
                ∂regularChartOpenVolume K.lim s c.domain
            else 0
          ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim)) 𝓘(ℝ) ∞ v (Ioo l r ×ˢ (W' : Set B.lim.Carrier)) := by
  classical
  intro R
  obtain ⟨o, ho⟩ := P.original_window_propagated_seed_jets hbh htimes σ hσ K
  refine ⟨o, ?_⟩
  intro s hs W w τ μ
  obtain ⟨c, hW, hseq, hemb, heat⟩ := ho s hs W w
  refine ⟨c, hW, hseq, hemb, ?_⟩
  intro B W' _ _ l₀ r₀ l r hl hr hlr hsl hrh hwide ψ hψ hcompact v
  have hconst : TendstoLocallyUniformly (fun _ : ℕ => ψ) ψ atTop := fun U hU _ =>
    ⟨univ, univ_mem, Eventually.of_forall fun _ y _ => refl_mem_uniformity hU⟩
  obtain ⟨κ, u, _, heq, hu, _⟩ := heat B W' hl hr hlr hsl hrh hwide (fun _ => ψ) ψ
    (tsupport ψ) hcompact (Eventually.of_forall fun _ => hψ)
    (Eventually.of_forall fun _ _ hy => image_eq_zero_of_notMem_tsupport hy) hconst
  exact hu.congr heq.symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
