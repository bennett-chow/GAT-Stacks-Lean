/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorRectangleNull
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RectangleRegularCrossings
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEmbeddedDerivative

/-! # Line increments of the genuine capped heat potential of the second zoom -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- Capped distinguished log-density on the regular chart part, assigned its cap
on every other Euclidean point. -/
def ZoomAtlas.cappedPotential {s : (P).times} (j : (P).flow.Slice s → Euc 4)
    (b : ℝ) : Euc 4 → ℝ :=
  SphericalEnd.regularCappedHeight (j '' A.interiorChartDomain s) (embeddedPotential j) b

/-- True physical rectangle parity supplies the inequality between increasing
longitudinal parameters, even when there are missing chart intervals between them. -/
theorem ZoomAtlas.ae_cappedPotential_increasing_lines
    (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ hs : s < 0,
    ∀ (j : (P).flow.Slice ⟨s, hs.le⟩ → Euc 4), Isometry j →
    ∀ T : Euc 4 ≃L[ℝ] Euc 3 × ℝ, MeasurePreserving T volume (volume.prod volume) →
    ∀ b : ℝ, ∀ᵐ p : (Euc 3 × ℝ) × ℝ, p.1.2 < p.2 →
      A.cappedPotential j b (T.symm (p.1.1, p.2)) - A.cappedPotential j b (T.symm p.1) ≤
        (Real.sqrt ((b-E.entropy)/(-s)) * ‖T.symm (0, 1)‖) * (p.2-p.1.2) := by
  classical
  filter_upwards [A.ae_compact_failed_rectangles_null hH, A.ae_euclidean_law hH] with s hn hu
  intro hs j hj T hT b
  let t : (P).times := ⟨s, hs.le⟩
  let D := j '' A.interiorChartDomain t
  let U := T.symm ⁻¹' D
  let F := embeddedPotential j ∘ T.symm
  have hD : IsOpen D := (hu hs.le hs j hj).1
  have hU : IsOpen U := hD.preimage T.symm.continuous
  have hF : ContinuousOn F U := fun y hy =>
    ((A.embeddedPotential_smoothAt hs j hj _ hy).continuousAt.comp
      T.symm.continuous.continuousAt).continuousWithinAt
  have hcap (y : Euc 3 × ℝ) : SphericalEnd.regularCappedHeight U F b y =
      A.cappedPotential j b (T.symm y) := by
    by_cases h : T.symm y ∈ D
    · exact (ite_eq_left (show y ∈ U from h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (show y ∉ U from h)).trans (ite_eq_right h).symm
  have hcross := SphericalEnd.ae_regular_capped_line_crossings hU hF b
    (fun V hV hwin htest => SphericalEnd.compact_rectangle_volume_zero_of_sampling hV
      (fun m l _ _ hm hl d hdd => hn hs j hj T hT m l l l hm hl d
        (fun W => ⟨hdd W, hdd W, hdd W⟩) b V hV hwin (fun i hi v hv x => by
          let y := T (j ((A.chart i).lim.slice ⟨s, interior_subset hi⟩ x))
          have inU : y ∈ U := by
            change T.symm (T _) ∈ j '' A.interiorChartDomain t
            rw [T.symm_apply_apply]
            exact ⟨_, mem_iUnion.mpr ⟨⟨i, hi⟩, x, rfl⟩, rfl⟩
          have he : F y = A.potential i s x := by
            change embeddedPotential j (T.symm (T _)) = _
            rw [T.symm_apply_apply]
            exact A.embeddedPotential_chart i hs hi j hj _
          exact he ▸ htest v hv y inU)))
  filter_upwards [hcross] with p hp hlr
  let Z (v : ℝ) := (p.1.1, v)
  let f := F ∘ Z
  let B := {v | Z v ∈ U ∧ f v < b}
  have hopen : IsOpen B := by
    have hz : Continuous Z := continuous_const.prodMk continuous_id
    exact (hF.comp hz.continuousOn (fun _ hx => hx)).isOpen_inter_preimage
      (hU.preimage hz) isOpen_Iio
  have hgrad (v : ℝ) (hv : v ∈ B) := A.hasDerivAt_line_potential_bound hs j hj T
    p.1.1 v hv.1 hv.2.le
  have hd := SphericalEnd.line_increment_le_of_rational_crossings hopen.measurableSet
    (f := f) (f' := deriv f) (fun v hv => (hgrad v hv).1.hasDerivWithinAt)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (fun v hv => (hgrad v hv).2) hlr.le
    (fun c d hc hd => hp c d hc hlr hd)
  simpa only [hcap] using hd

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
