/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineInitialHeat
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatTools

/-! # The heat equation in the synchronized physical marking -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler
open Bamler.MetricFlow RicciFlow.Geometry DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Topology NNReal Manifold ContDiff ENNReal
universe u
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- The actual round metrics on their negative time domain, extended solely to
satisfy the real-time family convention of the differential operators. -/
def roundHeatMetric (r : ℝ) : SmoothRiemannianMetric Cyl RoundCylinder :=
  cylinderSliceMetric (if h : r < 0 then ⟨r, h⟩ else ⟨-1, by norm_num⟩)

@[simp] theorem roundHeatMetric_of_neg {r : ℝ} (hr : r < 0) :
    roundHeatMetric r = cylinderSliceMetric ⟨r, hr⟩ := by simp [roundHeatMetric, hr]

namespace RoundWorldlineChart
variable {V : MetricFlowPair.{u} (Iic (0 : ℝ))} (C : RoundWorldlineChart V)

/-- At every strictly positive elapsed time the true bounded forward heat evolution
solves the standard time-dependent round cylinder equation. -/
theorem interior_heat (s : Iio (0 : ℝ)) {f : RoundCylinder → ℝ}
    (hf : Continuous f) (hK : HasCompactSupport f)
    {c d : ℝ} (hc : (s : ℝ) < c) (hd : d < 0) (hcd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily roundHeatMetric)
      (kernelEvolutionIn C.coordinates s f) := by
  let J := Ioo (s : ℝ) 0
  have hJ : J ⊆ C.chart.times := fun _ h => C.times_eq.symm ▸ h.2
  have hJI := hJ.trans C.chart.times_subset
  let s₀ : V.times := ⟨s, C.negative_subset s.2⟩
  have hafter (r : ℝ) (hr : r ∈ J) : s₀ ≤ (⟨r, hJI hr⟩ : V.times) := hr.1.le
  let ψ := f ∘ (C.coordinates s).symm
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuous hf
  have hm : Measurable ψ := hf.measurable.comp (C.coordinates s).symm.measurable
  have hB (x) : ‖ψ x‖ ≤ L := hL _
  let u := V.flow.heatFlowFrom s₀ hJI hafter ψ hm L hB
  have hb : ∃ L : ℝ, ∀ r x, |u.value r x| ≤ L :=
    ⟨L, V.flow.abs_heatFlowFrom_value_le s₀ hJI hafter ψ hm L hB⟩
  let w := kernelEvolutionIn C.coordinates s f
  have hh := C.chart.heat J hJ ordConnected_Ioo (fun r hr => by
    obtain ⟨v, hv, hv'⟩ := exists_between hr.1
    exact ⟨v, ⟨hv, hv'.trans hr.2⟩, hv'⟩) u hb (fun r => w r ∘ C.coord) (by
      intro r hr p
      change kernelEvolutionIn C.coordinates s f r (C.coord p) = _
      unfold kernelEvolutionIn
      rw [dite_eq_left (show r ∈ Iio (0 : ℝ) ∧ (s : ℝ) ≤ r from ⟨hr.2, hr.1.le⟩)]
      change ∫ y, ψ y ∂V.flow.kernel s₀ ⟨r, hJI hr⟩ hr.1.le
        (C.sliceHomeomorph ⟨r, hr.2⟩ (C.coord.symm (C.coord p))) = _
      rw [Diffeomorph.symm_apply_apply]
      rfl) c ⟨hc, hcd.trans_lt hd⟩ d ⟨hc.trans_le hcd, hd⟩ hcd
  apply (isHeatOn_comp_iff (g := C.chart.metric) (h := roundHeatMetric)
    hcd C.coord.isLocalDiffeomorph C.coord.surjective ?_).mp hh
  intro r hr p v z
  rw [roundHeatMetric_of_neg (hr.2.trans hd)]
  exact (C.inner_eq ⟨r, hr.2.trans hd⟩ p v z).symm

end RoundWorldlineChart
end BryantBlueprint
