/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRegularShrinkerEquation
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowAtlas

/-! # A shrinking atlas on every past time window of the selected tangent -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The chart images cover the original smooth-convergence locus on each open
negative time interval. On every chart the soliton potential is computed from
the distinguished density of that very tangent. -/
def HasNegativeWindowShrinkerAtlas : Prop :=
  ∀ a b : ℝ, a < b → b ≤ 0 →
    ∃ s : ℕ → ℕ, ∃ hs : StrictMono s,
      let D := P.subsequence s hs.tendsto_atTop
      let pairs := restrictFamily D.poleRows (Ioo a b)
      let C := restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)
      ∃ ht : ∀ o, (pairs o).times = Ioo a b,
      ∃ (hI : ∀ o, (pairs o).times.OrdConnected) (hIn : ∀ o, (pairs o).times.Nontrivial)
        (hc : RegularPartsCompatible pairs) (σ : ℕ → ℕ), StrictMono σ ∧
        ∃ (ι : Type) (_ : Countable ι) (K : ι → ConvergenceChart (fun o => pairs (o.map σ))
          (C.reindex (Option.map σ)) ∅),
          (∀ w ∈ smoothSet C ∅ hI hIn hc, ∃ i, ∃ y : (K i).lim.Carrier,
            ∃ ht : (w.time : ℝ) ∈ interior (K i).lim.times,
              (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = w) ∧
          (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
          (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧ (∀ i, TimewiseTendsto (K i)) ∧
          ∀ (i : ι) (W : Opens (K i).lim.Carrier) [SigmaCompactSpace W]
            (t : ℝ), t ∈ interior (K i).lim.times → ∀ x : W,
            let R := restrictFamily D.poleRows (Ioo a b) none
            let hI : R.times.OrdConnected := (ht none).symm ▸ ordConnected_Ioo
            let v := pullFun (K i).lim id (nonterminalDensity hI R.conjugate)
            let g := ((K i).lim.metric t).restrictOpen W
            let f (y : W) := -Real.log (v (t,y.val)) -
              (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
            metricRicciAt g x + hessTensorAt g f x = (1/(2*(0-t))) • metricTensor0S g x

/-- Unit almost-selfsimilarity on the prescribed rows gives the equation on
one countable covering atlas on each window. -/
theorem negativeWindowShrinkerAtlas_of_selfsimilar_rows (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    P.HasNegativeWindowShrinkerAtlas := by
  intro a b hab hb
  obtain ⟨s,hs,times,hI,hn,compat,σ,hσ,ι,hι,K,cover,trans,kernel,temp⟩ :=
    P.exists_common_atlas_on_original_window full conc hab hb
  refine ⟨s,hs,times,hI,hn,compat,σ,hσ,ι,hι,K,cover,trans,kernel,temp,?_⟩
  let D := P.subsequence s hs.tendsto_atTop
  have hgood : ∀ᶠ i in atTop, D.rowAlmostSelfsimilar i 0 (D.pole i) (ε (s i)) 1 :=
    hs.tendsto_atTop.eventually good
  intro i W _ t ht x
  exact D.tangent_regular_chart_shrinker_equation (vanish.comp hs.tendsto_atTop) hgood
    hb times σ hσ (K i) W ht x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
