/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorCappedLine
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.LongitudinalSymmetry

/-! # Almost-everywhere longitudinal Lipschitz estimate for the genuine capped potential -/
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

/-- Across every exceptional set, for every longitudinal splitting preserving volume,
the globally capped potential satisfies the a.e. endpoint distance estimate on lines.
The bound uses the length of the actual longitudinal vector for this splitting. -/
theorem ZoomAtlas.ae_cappedPotential_line_lipschitz
    (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ hs : s < 0,
    ∀ (j : (P).flow.Slice ⟨s, hs.le⟩ → Euc 4), Isometry j →
    ∀ T : Euc 4 ≃L[ℝ] Euc 3 × ℝ, MeasurePreserving T volume (volume.prod volume) →
    ∀ b : ℝ, ∀ᵐ p : (Euc 3 × ℝ) × ℝ,
      |A.cappedPotential j b (T.symm (p.1.1, p.2)) - A.cappedPotential j b (T.symm p.1)| ≤
        (Real.sqrt ((b - E.entropy) / (-s)) * ‖T.symm (0, 1)‖) * |p.2 - p.1.2| := by
  filter_upwards [A.ae_cappedPotential_increasing_lines hH] with s hh
  intro hs j hj T hT b
  let N : Euc 4 ≃ₗᵢ[ℝ] Euc 4 := LinearIsometryEquiv.neg ℝ
  let R := N.toContinuousLinearEquiv.trans T
  have hR : MeasurePreserving R volume (volume.prod volume) := hT.comp N.measurePreserving
  have he (y : Euc 3 × ℝ) : R.symm y = T.symm (-y) := (map_neg T.symm y).symm
  let : (volume : Measure (Euc 3)).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ : Euc 3 ≃ₗᵢ[ℝ] Euc 3).measurePreserving.map_eq⟩
  apply SphericalEnd.ae_abs_longitudinal_of_oriented (fun y => A.cappedPotential j b (T.symm y))
    _ (hh hs j hj T hT b)
  filter_upwards [hh hs j hj R hR b] with p hp hlr
  simpa only [he, map_neg, norm_neg] using hp hlr

/-- All orthonormal frames have longitudinal speed exactly one, so the
bound is the square root of the actual Hamilton sublevel energy. -/
theorem ZoomAtlas.ae_cappedPotential_orthonormal_lines
    (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ hs : s < 0,
    ∀ (j : (P).flow.Slice ⟨s, hs.le⟩ → Euc 4), Isometry j →
    ∀ e : Euc 4 ≃ₗᵢ[ℝ] WithLp 2 (Euc 3 × ℝ), ∀ b : ℝ,
    let T := SphericalEnd.longitudinalCoordinates e
    ∀ᵐ p : (Euc 3 × ℝ) × ℝ,
      |A.cappedPotential j b (T.symm (p.1.1, p.2)) - A.cappedPotential j b (T.symm p.1)| ≤
        Real.sqrt ((b - E.entropy) / (-s)) * |p.2 - p.1.2| := by
  filter_upwards [A.ae_cappedPotential_line_lipschitz hH] with s hh
  intro hs j hj e b
  let T := SphericalEnd.longitudinalCoordinates e
  have he : ‖T.symm (0, 1)‖ = 1 := by
    change ‖e.symm (WithLp.toLp 2 (0, (1:ℝ)))‖ = 1
    rw [e.symm.norm_map, WithLp.norm_toLp_snd, norm_one]
  simpa only [he, mul_one] using
    hh hs j hj T (SphericalEnd.longitudinalCoordinates_measurePreserving e) b

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
