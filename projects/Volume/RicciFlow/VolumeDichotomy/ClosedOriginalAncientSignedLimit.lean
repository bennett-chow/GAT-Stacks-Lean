/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCaloricField
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientHeatSquare
import RicciFlow.VolumeDichotomy.ClosedComparisonChartRicciSlab
import RicciFlow.VolumeDichotomy.ClosedSignedHeatPhysicalSlab

/-! # A signed caloric limit from the actual closed-source rows on a prescribed chart -/
noncomputable section
open Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A chart in the common ancient atlas has the original manifold dimension
at every represented source-interior time. -/
theorem original_strict_past_chart_dimension (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {t : ℝ} (ht : t ∈ K.lim.times) (y : K.lim.Carrier) : K.lim.dim = Module.finrank ℝ E := by
  obtain ⟨i,he⟩ := K.eventually_embedding.exists
  have hs := he.1 ht
  have times := (K.chart i).times_subset hs
  let φ := P.liftOriginalOpenSourceChart (σ i) (K.chart i)
  have hd := closedActualSliceChart_dim_eq hh (P.depth (σ i)) (P.metric (σ i)) (P.ricciFlow (σ i))
    (P.pole (σ i)) φ ⟨t,hs⟩ times.1.2 times.1.1 (K.toCarrier i y)
  have e := (he.2.2.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (K.chart i).dim)) at e
  exact (by simpa only [finrank_euclideanSpace_fin] using e : K.lim.dim = (K.chart i).dim).trans hd

/-- On any interior band of the global ancient atlas, every caloric family
of bounded kernel-weighted square mass has a smoothly converging subsequence.
The chart, its physical maps, and the distinguished limit law are fixed. -/
theorem exists_original_strict_past_signed_heat_limit (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [Nonempty W] [SigmaCompactSpace W]
    {l₀ r₀ l r : ℝ} (hl : l ∈ Ioo l₀ r₀) (hr : r ∈ Ioo l₀ r₀) (hlr : l < r)
    (hwide : Ioo l₀ r₀ ⊆ K.lim.times) (f : ℕ → ℝ → N → ℝ)
    (hf : ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed l₀ r₀ (hl.1.trans hl.2).le)
      (leviCivitaFamily (P.metric (σ i))) (f i))
    {B : ℝ} (hB : 0 ≤ B) (hmass : ∀ᶠ i in atTop, ∀ t ∈ Icc l r,
      (∫⁻ x, ENNReal.ofReal (f i t x ^ 2 * P.sliceKernelDensity t (σ i) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric (σ i) t)) ≤ ENNReal.ofReal B) :
    let F i := pullFun (K.chart i) (K.toCarrier i) (fun z => f i z.time z.point.val)
    let D := Ioo l r ×ˢ (W : Set K.lim.Carrier)
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))))
    ∃ (τ : ℕ → ℕ) (v : ℝ × K.lim.Carrier → ℝ), StrictMono τ ∧
      ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ v D ∧
      TendstoLocallyUniformlyOn (fun n => F (τ n)) v atTop D ∧
      (∀ c : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × V),
        ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (𝓡 K.lim.dim)) ∞ c.symm c.target →
          MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
            (fun n z => F (τ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      ∀ t ∈ Ioo l r, ∀ x : W, let g := (K.lim.metric t).restrictOpen W
        HasDerivAt (fun s => v (s, x.val)) (laplacian (LeviCivita g) g (fun y : W =>
          v (t, y.val)) x) t := by
  classical
  intro F D V
  let : SecondCountableTopology K.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  have hdim := P.original_strict_past_chart_dimension σ K (hwide hl)
    (Classical.choice (inferInstance : Nonempty W)).val
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hdim]; exact NeZero.ne _⟩
  let w i := pullFun (K.chart i) (K.toCarrier i)
    (fun z => P.sliceKernelDensity z.time (σ i) z.point.val)
  have wide : Icc l r ⊆ Ioo l₀ r₀ := fun _ ht => ⟨hl.1.trans_le ht.1, ht.2.trans_lt hr.2⟩
  obtain ⟨o, he, hgeom⟩ := closedChart_exists_ricci_slab_tail K hlr (wide.trans hwide)
  obtain ⟨hm, hg, hj⟩ := hgeom W
  have heat := P.original_strict_past_caloric_on_chart σ K
  have heatW := P.original_strict_past_caloric_pullback σ K
  obtain ⟨q, hq⟩ := eventually_atTop.mp ((heat.and heatW).and hf)
  let idx (n : ℕ) := n+q+o
  have hidx : StrictMono idx := fun _ _ h => Nat.add_lt_add_right (Nat.add_lt_add_right h q) o
  have hi (n : ℕ) := hq (idx n) (show q ≤ idx n by dsimp [idx]; omega)
  let m (n : ℕ) (t : ℝ) := (localPullMetric ((K.chart (idx n)).metric t) (K.toCarrier (idx n))
    (he (n+q))).restrictOpen W
  let g (t : ℝ) := (K.lim.metric t).restrictOpen W
  have hstage (n : ℕ) := (hi n).1.1.choose_spec l₀ r₀ (hl.1.trans hl.2).le hwide (f (idx n))
    (hi n).2 l hl r hr hlr.le
  have hstageW (n : ℕ) := (hi n).1.2.choose_spec W l₀ r₀ (hl.1.trans hl.2).le hwide (f (idx n))
    (hi n).2 l hl r hr hlr.le
  have hadd : StrictMono (fun n : ℕ => n+q) := fun _ _ h => Nat.add_lt_add_right h q
  have hchart := P.original_strict_past_signed_square_mass σ K f (Icc l r) B hmass
  obtain ⟨τ, v, hτ, hv, hval, hjets, heq⟩ := closedLine_smooth_signed_limit_on_ricci_slab
    W hlr m g (fun n => hm (n+q)) hg (g l)
    (fun C hC j η hη => eventually_atTop.mp (hadd.tendsto_atTop.eventually (hj (g l) C hC j η hη)))
    (fun n => F (idx n)) (fun n t (x : W) => w (idx n) (t,x.val))
    (fun n => (hstage n).jointSmooth.mono (prod_mono Subset.rfl (subset_univ _)))
    (fun n t ht x => by
      simpa only [laplacianAt_leviCivitaFamily, sliceLaplacian, F, m, zero_mul, add_zero] using
        (hstageW n).equation t ht x)
    (fun c d hlc _ hdr => by
      refine ⟨B, hB, ?_⟩
      filter_upwards [hidx.tendsto_atTop.eventually hchart] with n H t ht
      have hs : t ∈ Icc l r := (Icc_subset_Icc hlc.le hdr.le) ht
      obtain ⟨_, H⟩ := H
      obtain ⟨hc, hb⟩ := H t ⟨hs, hwide (wide hs)⟩ W
      let : MeasurableSpace W := borel W
      let : BorelSpace W := ⟨rfl⟩
      exact ⟨hc.measurable, hb⟩)
    (fun c d hlc _ hdr C hC => by
      let Z := Icc c d ×ˢ (Subtype.val '' C)
      have hZ : IsCompact Z := isCompact_Icc.prod (hC.image continuous_subtype_val)
      have hin (z : ℝ × K.lim.Carrier) (hz : z ∈ Z) : z.1 ∈ interior K.lim.times := by
        exact (isOpen_Ioo.subset_interior_iff.mpr hwide)
          (wide ((Icc_subset_Icc hlc.le hdr.le) hz.1))
      obtain ⟨δ, hδ, H⟩ :=
        P.original_strict_past_actual_density_lower_on_compact full hH σ hσ K Z hZ hin
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hidx.tendsto_atTop.eventually H] with n H t ht y hy
      obtain ⟨ht', hh'⟩ := H (t,y.val) ⟨ht, ⟨y,hy,rfl⟩⟩
      simpa only [w, SmoothConvergence.pullFun, dite_eq_left ht', RegularChart.toSpaceTime_time,
        RegularChart.toSpaceTime_point] using hh')
  exact ⟨idx ∘ τ, v, hidx.comp hτ, hv, hval, hjets, heq⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
