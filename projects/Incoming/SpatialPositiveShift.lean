/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialResolventRegular
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # The shifted real Laplacian on the original compact metric -/

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Met" => SmoothRiemannianMetric I M
local notation "Sc" => C^∞⟮I, M; ℝ⟯

open DifferentialGeometry.Geometry.Connection

/-- Invert the unit shift after multiplying the metric by twice
the shift parameter. The right side has a minus sign because the
resolvent is that of one minus the Laplacian. -/
theorem spatial_positive_shift (g : Met) : SpatialPositiveShift g := by
  intro l hl f
  have hc : 0 < 2 * l := by positivity
  let G := scaleMetric (2 * l) hc g
  let u : SmoothScalar G := ⟨fun x => -(l⁻¹) * f x, contMDiff_const.mul f.contMDiff⟩
  obtain ⟨v, _, hv⟩ := spatial_resolvent_regular G u
  let w : Sc := ⟨v.toFun, v.smooth⟩
  refine ⟨w, fun x => ?_⟩
  have he : w x - ΔG G w x = -(l⁻¹) * f x := congrFun (congrArg SmoothScalar.toFun hv) x
  have hs : ΔG G w x = (2 * l)⁻¹ * ΔG g w x := by
    change ΔG (scaleMetric (2 * l) hc g) ⟨v.toFun, v.smooth⟩ x =
      (2 * l)⁻¹ * ΔG g ⟨v.toFun, v.smooth⟩ x
    rw [← laplacian_levi_eq, ← laplacian_levi_eq, LeviCivita_eq_leviCivitaConnectionOfMetric,
      lcConn_scaleMetric]
    exact laplacian_scaleMetric (2 * l) hc (LeviCivita g) g
      ((gradientFun_contMDiffAt g (v.smooth x)).mdifferentiableAt (by simp))
  rw [hs] at he
  field_simp at he
  linarith


end MMPCheck.Projective
end
