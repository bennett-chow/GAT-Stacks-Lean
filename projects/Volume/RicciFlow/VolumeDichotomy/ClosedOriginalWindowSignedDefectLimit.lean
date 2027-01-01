/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPhysicalDefects
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCaloricField
import RicciFlow.VolumeDichotomy.ClosedSignedHeatSlabDefects
import RicciFlow.VolumeDichotomy.ClosedComparisonChartRicciSlab

/-! # Comparison of the physical gradient and Hessian of a smooth signed heat limit -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 650000 in
-- The physical and chart-side derivatives are compared on the same dependent row.
/-- On the very extraction giving a smooth signed heat limit, both original
closed-row defects converge to its intrinsic defects. The two connections and
metrics are transported through the physical slice maps of this atlas member. -/
theorem original_window_signed_heat_defects_converge {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
    {l₀ r₀ l r : ℝ} (hl : l ∈ Ioo l₀ r₀) (hr : r ∈ Ioo l₀ r₀) (hlr : l < r)
    (hwide : Ioo l₀ r₀ ⊆ K.lim.times) (f : ℕ → ℝ → N → ℝ)
    (hf : ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed l₀ r₀ (hl.1.trans hl.2).le)
      (leviCivitaFamily (P.metric (σ i))) (f i))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (u : ℝ × K.lim.Carrier → ℝ) :
    let F i := pullFun (K.chart i) (K.toCarrier i) (fun z => f i z.time z.point.val)
    let D := Ioo l r ×ˢ (W : Set K.lim.Carrier)
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))))
    ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ u D →
    (∀ c : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × V),
      ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (𝓡 K.lim.dim)) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
          (fun n z => F (τ n) (c.symm z)) (fun z => u (c.symm z))) →
    ∀ t ∈ Ioo l r, ∀ x : W,
      let m := (K.lim.metric t).restrictOpen W
      let v (z : W) := u (t, z.val)
      let G i := P.metric (σ i) t
      Tendsto (fun i => pullFun (K.chart (τ i)) (K.toCarrier (τ i)) (fun z =>
        |normGradSqFun (G (τ i)) (f (τ i) t) z.point.val - 1|) (t,x.val))
        atTop (𝓝 |normGradSqFun m v x - 1|) ∧
      Tendsto (fun i => pullFun (K.chart (τ i)) (K.toCarrier (τ i)) (fun z =>
        normSq0S (G (τ i)) z.point.val 2 (hessTensorAt (G (τ i)) (f (τ i) t) z.point.val))
        (t,x.val)) atTop (𝓝 (normSq0S m x 2 (hessTensorAt m v x))) := by
  intro F D V hu hj t ht x m v G
  have band : Icc l r ⊆ Ioo l₀ r₀ := fun _ h => ⟨hl.1.trans_le h.1, h.2.trans_lt hr.2⟩
  have hin := band (Ioo_subset_Icc_self ht)
  have htop := ((htimes none).le (K.lim.times_subset (hwide hin))).2.trans_le hbh
  have hdim := P.original_window_convergence_chart_dimension htimes σ hσ K (hwide hin) htop x.val
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hdim]; exact NeZero.ne _⟩
  have hc := P.original_window_caloric_on_chart htimes σ K
  have hd := P.original_window_physical_splitting_defects hbh htimes σ hσ K
  obtain ⟨o, ho⟩ := eventually_atTop.mp (hτ.tendsto_atTop.eventually ((hc.and hd).and hf))
  let s (i : ℕ) := i+o
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h o
  let κ := τ ∘ s
  have hκ : StrictMono κ := hτ.comp hs
  have row (i : ℕ) := ho (s i) (Nat.le_add_left o i)
  let M' (i : ℕ) (q : ℝ) := (localPullMetric ((K.chart (κ i)).metric q) (K.toCarrier (κ i))
    (row i).1.2.choose).restrictOpen W
  let g (q : ℝ) := (K.lim.metric q).restrictOpen W
  have hflow := (K.lim.isRicciFlowOn.mono (band.trans hwide)).restrictOpen W
  let S : SolutionOn (RealTimeInterval.closed l r hlr.le) := { base.metric := g }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hlr hflow
  have smooth (i : ℕ) := ((row i).1.1.choose_spec l₀ r₀ (hl.1.trans hl.2).le hwide (f (κ i))
    (row i).2 l hl r hr hlr.le).jointSmooth
  have H := closedLine_intrinsic_defects_of_smooth_signed_limit W hlr M' S hS (g l)
    (fun C hC j η hη => eventually_atTop.mp (eventually_fixed_metric_jets_of_moving_reference
      (g l) g M' hlr.le (hflow.locallySmooth l (left_mem_Icc.mpr hlr.le) r
        (right_mem_Icc.mpr hlr.le) hlr.le).contMDiffOn hC j (fun e he => by
          filter_upwards [hκ.tendsto_atTop.eventually (K.metric_tendsto (Subtype.val '' C)
            (hC.image continuous_subtype_val) l r (band.trans hwide) j e he)] with i hi q hq
          obtain ⟨_, hi⟩ := hi
          exact (metricDerivNormSupOn_restrictOpen _ _ _ W C j).trans_lt (hi q hq)) hη))
    (fun i => F (κ i)) u (fun i => (smooth i).mono (prod_mono Subset.rfl (subset_univ _)))
    hu (fun c hc => (hj c hc).comp_subseq hs) ht x
  have same (i : ℕ) := (row i).1.2.choose_spec t (hwide hin)
  let emb (i : ℕ) (p : W) := ((K.chart (κ i)).slice ⟨t,(same i).choose⟩
    (K.toCarrier (κ i) p.val)).val
  have heq (i : ℕ) : (fun p : W => F (κ i) (t,p.val)) = f (κ i) t ∘ emb i := by
    funext p
    have htime : t ∈ (K.chart (κ i)).times := (same i).choose
    change pullFun (K.chart (κ i)) (K.toCarrier (κ i)) _ (t,p.val) = _
    exact (dite_eq_left htime).trans rfl
  have ident (i : ℕ) := (same i).choose_spec W
    (⟨f (κ i) t, (row i).2.sliceSmooth t (Ioo_subset_Icc_self hin)⟩ : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) x
  constructor
  · apply (tendsto_add_atTop_iff_nat o).mp
    apply H.1.congr'
    exact Eventually.of_forall fun i => by
      have htime : t ∈ (K.chart (τ (i+o))).times := (same i).choose
      simp only [SmoothConvergence.pullFun, dite_eq_left htime, heq, RegularChart.toSpaceTime_point]
      exact (ident i).1
  · apply (tendsto_add_atTop_iff_nat o).mp
    apply H.2.congr'
    exact Eventually.of_forall fun i => by
      have htime : t ∈ (K.chart (τ (i+o))).times := (same i).choose
      simp only [SmoothConvergence.pullFun, dite_eq_left htime, heq, RegularChart.toSpaceTime_point]
      exact (ident i).2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
