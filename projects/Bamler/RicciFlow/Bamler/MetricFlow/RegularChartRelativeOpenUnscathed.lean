/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartOpenUnscathed

/-!
# Open unscathedness on the actual relative time domain

A chart only needs to cover the open time window intersected with the metric
flow's carrier. This is the original-domain adapter used in Bamler III §15;
the spatial radius and the actual regular-part spacetime are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry RicciFlow.Geometry
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

universe u
namespace Bamler.MetricFlow.RegularChart
attribute [local instance] borelOf
variable {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- The actual relative time window suffices for open unscathedness. The ball
radius is unchanged, and times outside the metric flow's carrier are not required. -/
theorem isOpenUnscathed_toRegularPartChart_of_relative_window
    (φ : F.RegularChart) (c : φ.Carrier) {t₀ : ℝ} (hT : t₀ ∈ φ.openTimes) {r Tm Tp : ℝ} (hr : 0 < r)
    (hK : IsCompact (closure (riemannianBallOf (φ.metric t₀) c (2 * r))))
    (hwin : Ioo (t₀ - Tm) (t₀ + Tp) ∩ I ⊆ φ.openTimes) :
    (F.regularPartSpacetime hI hIn hcompat).IsOpenUnscathed (φ.toRegularPartChart (c, ⟨t₀, hT⟩))
      r Tm Tp := by
  have hcap := φ.sliceBall_subset_image_riemannianBallOf hI hIn hcompat c hT
    (by positivity : 0 < 2 * r) hK
  rw [mul_div_cancel_left₀ r two_ne_zero] at hcap
  refine ⟨fun D' hD' => ?_, fun y hy t ht => ?_⟩
  · let f : φ.Carrier → (F.regularPartSpacetime hI hIn hcompat).slice
        ((F.regularPartSpacetime hI hIn hcompat).time (φ.toRegularPartChart (c, ⟨t₀, hT⟩))) :=
      fun y => ⟨φ.toRegularPartChart (y, ⟨t₀, hT⟩), rfl⟩
    have hf : Continuous f :=
      (φ.toRegularPartChart.continuous.comp (Continuous.prodMk_left _)).subtype_mk _
    have hK' := hK.image hf
    refine hK'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK'.isClosed)
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hcap ((F.regularPartSpacetime hI hIn hcompat).sliceBall_mono _
      hD'.le hz)
    exact ⟨y, subset_closure hy, Subtype.ext hyz⟩
  · obtain ⟨q, -, rfl⟩ := hcap hy
    have hto : t ∈ φ.openTimes := hwin ht
    have hseg : uIcc t₀ t ⊆ φ.openTimes :=
      φ.ordConnected_openTimes.uIcc_subset hT hto
    exact (RicciFlowSpacetime.survivesTo_chart (𝓢 := F.regularPartSpacetime hI hIn hcompat)
      ⟨φ, rfl⟩ q hT hto hseg).mem_survivalTimes

end Bamler.MetricFlow.RegularChart
