/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicActionEnergy
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import DifferentialGeometry.Geometry.Metric.CurveSpeed

/-! # Physical displacement of a calibrated trajectory in the reference slice metric -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1200000 in
-- The curvature bound is sampled on worldlines at the spatial positions of the curve.
/-- In a regular comparison chart, control of curvature throughout the swept slab bounds
the actual displacement measured by the initial metric. The speed factor uses the
conserved initial calibrated potential and the minimum backward age on the interval. -/
theorem calibrated_trajectory_reference_slice_displacement {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V]
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) (γ : ℝ → V) {J : Set ℝ}
    (hJ : IsOpen J) (hc : IsPreconnected J)
    (hinside : J ⊆ interior K.lim.times)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 K.lim.dim) 1 γ J)
    {s t C : ℝ} (st : s < t) (seg : Icc s t ⊆ J)
    (curv : ∀ q ∈ Icc s t, ∀ r ∈ Icc s t,
      CheegerGromovCompactness.curvDerivNorm 0 (K.lim.metric r) (γ q).val ≤ C) :
    let A := restrictFamily P.poleRows (Ioo a b) none
    let hI : A.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI A.conjugate)
    let g (r : ℝ) := (K.lim.metric r).restrictOpen V
    let F (r : ℝ) (y : V) := -Real.log (v (r,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-r)) - W
    (∀ t ∈ J, mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ t (1 : ℝ) =
      -gradientFun (g t) (F t) (γ t)) →
    riemannianEDistOf (g s) (γ s) (γ t) ≤ ENNReal.ofReal
      (Real.sqrt (Real.exp (2 * ((K.lim.dim : ℝ) ^ 2 * C) * (t - s)) * (F s (γ s) / (0-t)))) *
        ENNReal.ofReal (t-s) := by
  intro A hI v g F path
  have deriv (r : ℝ) (hr : r ∈ J) : MDifferentiableAt 𝓘(ℝ) (𝓡 K.lim.dim) γ r :=
    (hγ.contMDiffAt (hJ.mem_nhds hr)).mdifferentiableAt (by norm_num)
  have energy := P.tangent_regular_characteristic_curvature_speed_energy hε hgood hb htimes
    σ hσ K V W anchor γ hJ hc hinside deriv path s (seg (left_mem_Icc.mpr st.le))
  have inside : Icc s t ⊆ K.lim.times := fun _ hr => interior_subset (hinside (seg hr))
  have neg : t < 0 := ((htimes none).le (K.lim.times_subset
    (inside (right_mem_Icc.mpr st.le)))).2.trans_le hb
  let Λ := Real.exp (2 * ((K.lim.dim : ℝ) ^ 2 * C) * (t - s))
  apply DifferentialGeometry.Geometry.riemannianEDistOf_le_of_curve_speed_bound (g s) st.le
    (hγ.mono seg)
  intro q hq
  have qi : q ∈ Icc s t := Ioo_subset_Icc_self hq
  let w := mfderiv 𝓘(ℝ) (𝓡 K.lim.dim) γ q (1 : ℝ)
  have bound := (energy q (seg qi)).2 (0-t) (sub_pos.mpr neg) (sub_le_sub_left qi.2 0)
  change metricScalarAt (g q) (γ q) + (g q).inner (γ q) w w ≤ F s (γ s) / (0-t) at bound
  have scalar := P.tangent_regular_chart_scalar_nonnegative hε hgood hb htimes σ hσ K V
    (hinside (seg qi)) (γ q)
  have speed := (le_add_of_nonneg_left scalar).trans bound
  have comp : (g s).inner (γ q) w w ≤ Λ * (g q).inner (γ q) w w := by
    dsimp only [g]
    rw [SmoothRiemannianMetric.restrictOpen_inner,SmoothRiemannianMetric.restrictOpen_inner]
    simpa only [Λ,finrank_euclideanSpace_fin] using
      RicciFlow.Geometry.ChartCutoff.metric_inner_le_of_curvDerivNorm_le K.lim.metric
        K.lim.isRicciFlowOn st inside (curv q qi) (left_mem_Icc.mpr st.le) qi _
  exact Real.sqrt_le_sqrt (comp.trans (mul_le_mul_of_nonneg_left speed (Real.exp_pos _).le))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
