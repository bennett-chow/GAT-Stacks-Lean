/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityEnergy
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowVanishingEnergy
import RicciFlow.Bamler.Entropy.PointedScalarSoliton

/-! # The scalar selfsimilar identity on the original tangent atlas

The original full-source scalar energy detects the absolute scalar error on
any prescribed comparison member. This is the scalar counterpart of the
squared tensor-defect argument in Bamler III, arXiv v2,
Thm_limit_from_selfsimilar, eq_soliton_eq_limit_2. The constant is the selected
source Nash limit; identifying it with the limit Nash entropy is separate.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Bamler.Entropy RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Every continuous chart limit of the actual scalar brackets equals the
same selected source Nash constant. Source joint continuity, probability,
and vanishing energy are derived from the actual closed flows and unit tests;
no separate integrability, tail, density or metric-comparison premise is used. -/
theorem original_tangent_chart_scalar_bracket_eq {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [Nonempty V] [SigmaCompactSpace V]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {l r : ℝ} (hlr : l < r) (hr : r < 0)
    {J : Set ℝ} (hJ : IsOpen J) (hband : J ⊆ Icc l r) (ht : J ⊆ K.lim.times)
    (v : ℝ → V → ℝ) (hv : ContinuousOn (uncurry v) (J ×ˢ univ)) :
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let B i t x := perelmanDifferentialBracket (P.metric i t) (0-t)
      (kernelPotential (P.metric i) (H i) t 0 (P.pole i)) x
    (∀ t ∈ J, ∀ x : V, Tendsto (fun i => pullFun (K.chart (τ i)) (K.toCarrier (τ i))
      (fun z => B (σ (τ i)) z.time z.point.val) (t,x.val)) atTop (𝓝 (v t x))) →
      ∀ t ∈ J, ∀ x : V, v t x = W := by
  intro H B hval
  have energy := P.scalar_selfsimilar_error_energy_at_anchor_limit hε hgood hW (l := l) hr
  have late := (hσ.comp hτ).tendsto_atTop
  have zero : ∀ t ∈ J, ∀ x : V, |v t x - W| = 0 := by
    apply P.original_window_defect_eq_zero hb htimes σ hσ K V τ hτ hr hJ hband ht
      (fun i t x => |B (σ (τ i)) t x - W|)
      (fun _ _ _ => abs_nonneg _) _ (fun t x => |v t x - W|)
      ((hv.sub continuousOn_const).abs) _ (energy.comp late)
    · have depth : Tendsto (fun n => (P.depth n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp P.depth_tendsto
      filter_upwards [late.eventually (depth.eventually (eventually_gt_atTop (-l)))] with i hi
      let n := σ (τ i)
      have hn : -l < (P.depth n : ℝ) := hi
      let q := -((P.depth n : ℝ) + 1)
      have hq : q < l := by dsimp only [q]; linarith
      have hq₀ := hq.trans (hlr.trans hr)
      let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth n) 0 le_rfl) :=
        { base.metric := P.metric n }
      have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hq₀ (P.ricciFlow n)
      have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric n)
        ordConnected_Icc (P.ricciFlow n).locallySmooth q (left_mem_Icc.mpr hq₀.le) 0
        (right_mem_Icc.mpr hq₀.le) hq₀.le
      have hc := kernelPotential_bracket_continuousOn S hS hK
        ((P.ricciFlow n).locallySmooth q (left_mem_Icc.mpr hq₀.le) 0
          (right_mem_Icc.mpr hq₀.le) hq₀.le) le_rfl
        (show Ioo q 0 ⊆ (closedPoleSlab (P.depth n) 0 le_rfl).carrier from
          fun _ h => ⟨h.1.le, h.2.le⟩) (P.pole n)
      exact ((hc.mono (prod_mono
        (show Icc l r ⊆ Ioo q 0 from fun _ h => ⟨hq.trans_le h.1, h.2.trans_lt hr⟩)
        Subset.rfl)).sub continuousOn_const).abs
    · intro t hj x
      apply (((hval t hj x).sub_const W).abs).congr'
      filter_upwards [hτ.tendsto_atTop.eventually K.eventually_embedding] with i hi
      simp only [SmoothConvergence.pullFun, dite_eq_left (hi.1 (ht hj)),
        RegularChart.toSpaceTime_time, RegularChart.toSpaceTime_point]
  intro t hj x
  exact sub_eq_zero.mp (abs_eq_zero.mp (zero t hj x))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
