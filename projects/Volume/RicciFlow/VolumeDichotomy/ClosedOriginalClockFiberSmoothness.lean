/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalClockFiberProductCharts

/-! # Smoothness on the embedded physical time fiber of the covered spacetime -/
noncomputable section
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The actual embedding of an original slice into the covered spacetime is smooth. -/
theorem original_clock_fiber_inclusion_contMDiff
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (t : ℝ) (n : ℕ) :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K t n
    ∀ (e : V → CoveredRegularSpacetime F (range fun i => (K i).lim) n),
      (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : F.regularPart)) →
      ContMDiff (𝓡 n) (coveredSpacetimeModel n) ∞ e := by
  intro F V e native x
  obtain ⟨i, hn, u, b, a, _, chart, rfl, eq⟩ :=
    P.original_clock_fiber_product_chart σ K t n e native x
  let φ := (K i).lim
  let : Nonempty (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier) :=
    ⟨(u,a)⟩
  let D := φ.coveredRegularPartialDiffeomorph (A := range fun j => (K j).lim) conc
    (mem_range_self i) hn
  apply (chart a).contMDiffAt_of_comp
  have incl : ContMDiff (𝓡 φ.dim) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ (fun y : φ.Carrier => (u,y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hd : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) ∞ D (u,a) :=
    D.contMDiffOn_toFun.contMDiffAt (D.open_source.mem_nhds (mem_univ _))
  have identity : e ∘ b = D ∘ (fun y : φ.Carrier => (u,y)) := funext eq
  rw [identity]
  exact hd.comp a (incl a)

/-- A map into an original regular slice is smooth precisely when its physical
spacetime realization is smooth. Chart inversion recovers its spatial coordinates
while the physical time stays fixed. This applies to endpoint maps across charts. -/
theorem original_clock_fiber_contMDiff_iff
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (t : ℝ) (n : ℕ)
    {B C T : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace C]
    (J : ModelWithCorners ℝ B C) [TopologicalSpace T] [ChartedSpace C T] :
    let F := (P.originalOpenPairs none).flow
    let V := P.originalAtlasSliceDomain σ K t n
    ∀ (e : V → CoveredRegularSpacetime F (range fun i => (K i).lim) n)
      (_ : ∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : F.regularPart)) (g : T → V),
      ContMDiff J (𝓡 n) ∞ g ↔ ContMDiff J (coveredSpacetimeModel n) ∞ (e ∘ g) := by
  intro F V e native g
  refine ⟨(P.original_clock_fiber_inclusion_contMDiff σ K conc t n e native).comp, ?_⟩
  intro smooth z
  obtain ⟨i, hn, u, b, a, ut, chart, init, eq⟩ :=
    P.original_clock_fiber_product_chart σ K t n e native (g z)
  let φ := (K i).lim
  let : Nonempty (φ.toRegularPartChart.interiorTimeDomain × φ.toRegularPartChart.Carrier) :=
    ⟨(u,a)⟩
  let D := φ.coveredRegularPartialDiffeomorph (A := range fun j => (K j).lim) conc
    (mem_range_self i) hn
  have start : (e ∘ g) z ∈ D.target := by
    change e (g z) ∈ D.target
    rw [← init, eq]
    exact D.map_source' (mem_univ (u,a))
  let coords := D.symm ∘ (e ∘ g)
  have inv := D.contMDiffOn_invFun.contMDiffAt (D.open_target.mem_nhds start)
  have sc : ContMDiffAt J ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ coords z := inv.comp z (smooth z)
  have inj : Injective e := fun x y same => Subtype.ext (SliceManifold.val_injective
    ((native x).symm.trans ((congrArg CoveredRegularSpacetime.nativePoint same).trans (native y))))
  apply ((chart.contMDiff _).comp z (contMDiffAt_snd.comp z sc)).congr_of_eventuallyEq
  filter_upwards [(smooth z).continuousAt (D.open_target.mem_nhds start)] with w inside
  change g w = b (coords w).2
  apply inj
  rw [eq]
  have recover : D (coords w) = e (g w) := D.right_inv' inside
  have phase : ((coords w).1 : ℝ) = t :=
    (congrArg CoveredSpacetime.clock recover).trans
      ((congrArg (fun p : F.regularPart => (p.val.time : ℝ)) (native (g w))).trans
        (g w).val.time_val)
  have same : (coords w).1 = u := Subtype.ext (phase.trans ut.symm)
  exact recover.symm.trans (congrArg D (Prod.ext same rfl))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
