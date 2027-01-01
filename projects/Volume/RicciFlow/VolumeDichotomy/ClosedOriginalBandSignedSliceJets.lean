/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCaloricField
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowComparisonSliceJets
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRestrict

/-! # Signed spatial jets on the fixed embeddings of an original atlas band -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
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
/-- For a signed heat field on the closed rows, the jets from one atlas band
give all spatial jets on any smaller slice domain with its prescribed
embeddings. Both the field and the chart retain the original row indices. -/
theorem original_band_signed_jets_on_slice_embeddings {a b : ℝ}
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex (Option.map σ)) ∅)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (W : Opens K.lim.Carrier)
    {l₀ r₀ l r : ℝ} (hl : l ∈ Ioo l₀ r₀) (hr : r ∈ Ioo l₀ r₀) (hlr : l < r)
    (hwide : Ioo l₀ r₀ ⊆ K.lim.times) (f : ℕ → ℝ → N → ℝ)
    (hf : ∀ᶠ i in atTop, IsHeatOn (RealTimeInterval.closed l₀ r₀ (hl.1.trans hl.2).le)
      (leviCivitaFamily (P.metric (σ i))) (f i)) (u : ℝ × K.lim.Carrier → ℝ) :
    let F i := pullFun (K.chart (τ i)) (K.toCarrier (τ i))
      (fun z => f (τ i) z.time z.point.val)
    let D := Ioo l r ×ˢ (W : Set K.lim.Carrier)
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim))))
    ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ u D →
    TendstoLocallyUniformlyOn F u atTop D →
    (∀ c : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × V),
      ContMDiffOn 𝓘(ℝ, ℝ × V) (𝓘(ℝ).prod (𝓡 K.lim.dim)) ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
          (fun i z => F i (c.symm z)) (fun z => u (c.symm z))) →
    ∀ t ∈ Ioo l r, ∀ (U : Opens K.lim.Carrier), U ≤ W → ∀ e : ℕ → U → N,
      (∀ᶠ i in atTop, ∃ ht : t ∈ (K.chart (τ i)).times, ∀ x : U,
        e i x = ((K.chart (τ i)).slice ⟨t,ht⟩ (K.toCarrier (τ i) x.val)).val) →
      ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (fun x : U => u (t,x.val)) ∧
        (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f (τ i) t)) ∧
        ∀ x : U, MapCInfConvergenceOnCompacts (extChartAt (𝓡 K.lim.dim) x).target
          (fun i => scalarOnE (I := 𝓡 K.lim.dim) x (f (τ i) t ∘ e i))
          (scalarOnE (I := 𝓡 K.lim.dim) x (fun y : U => u (t,y.val))) := by
  intro F D V hu hval hj t ht U hU e he
  have hsub : Ioo l r ×ˢ (U : Set K.lim.Carrier) ⊆ D := prod_mono Subset.rfl hU
  have jets : CInfLocConvergesOn (n := K.lim.dim) D F u := by
    refine ⟨hval, ?_⟩
    let Jets (m : ℕ) : Prop :=
      ∀ c : OpenPartialHomeomorph (ℝ × K.lim.Carrier) (ℝ × EuclideanSpace ℝ (Fin m)),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓘(ℝ).prod (𝓡 K.lim.dim)) ∞
          c.symm c.target →
          MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' D)
            (fun i z => F i (c.symm z)) (fun z => u (c.symm z))
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)) = K.lim.dim :=
      finrank_euclideanSpace_fin
    exact Eq.mp (congrArg Jets hd) hj
  have hin : t ∈ Icc l₀ r₀ := ⟨(hl.1.trans ht.1).le,(ht.2.trans hr.2).le⟩
  refine ⟨contMDiffOn_univ.mp (hu.comp (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn
    (fun x _ => ⟨ht,hU x.property⟩)), ?_, ?_⟩
  · exact (hτ.tendsto_atTop.eventually hf).mono fun i h => h.sliceSmooth t hin
  · apply closedLine_comparison_slice_jets U isOpen_Ioo F u ht (fun i => f (τ i) t ∘ e i)
        _ _ (hu.mono hsub) (jets.mono hsub)
    · filter_upwards [he] with i hi x
      obtain ⟨ht',hm⟩ := hi
      change f (τ i) t (e i x) = _
      rw [hm]
      simp only [F, SmoothConvergence.pullFun, dite_eq_left ht', RegularChart.toSpaceTime_time,
        RegularChart.toSpaceTime_point]
    · filter_upwards [hτ.tendsto_atTop.eventually
        ((P.original_window_caloric_on_chart htimes σ K).and hf)] with i hi
      exact (hi.1.choose_spec l₀ r₀ (hl.1.trans hl.2).le hwide (f (τ i)) hi.2 l hl r hr
        hlr.le).jointSmooth.mono (prod_mono Subset.rfl (subset_univ _))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
