/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Diffeomorph.Flow

/-!
# Continuous families of whole compact-support flow trajectories

The vector field is smooth and compactly supported on a finite-dimensional
boundaryless manifold. The existing pinned flow construction supplies the
global smooth flow. This module packages its actual curves in the canonical
continuous-map space and exposes their evaluation, initial point, equation,
and measurability.

No Riemannian metric or metric completeness is assumed. Time is the ordinary
forward ODE parameter, not Ricci-flow time. Restriction to a finite interval
retains both endpoints. This module does not assert a Jacobian identity.
-/

noncomputable section

open scoped Manifold ContDiff Topology
namespace Diffeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (v : (x : M) → TangentSpace I x)
  (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
    (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
  (hsupp : IsCompact (tsupport v))

/-- The canonical continuous family of whole trajectories of the compactly
supported vector field, using the compact-open topology on continuous curves. -/
noncomputable def compactSupportTrajectories : C(M, C(ℝ, M)) :=
  ContinuousMap.curry
    ⟨fun p : M × ℝ => compactSupportFlow v hv hsupp p.2 p.1,
      (contMDiff_compactSupportFlow v hv hsupp).continuous.comp continuous_swap⟩

/-- Evaluation agrees with the actual global flow, at every real time. -/
theorem compactSupportTrajectories_apply (x : M) (t : ℝ) :
    compactSupportTrajectories v hv hsupp x t = compactSupportFlow v hv hsupp t x :=
  rfl

/-- Each trajectory starts at its indexing point. -/
theorem compactSupportTrajectories_initial (x : M) :
    compactSupportTrajectories v hv hsupp x 0 = x := by
  rw [compactSupportTrajectories_apply, compactSupportFlow_zero]
  rfl

/-- Each bundled trajectory solves the vector-field equation on the whole real line. -/
theorem isMIntegralCurve_compactSupportTrajectories (x : M) :
    IsMIntegralCurve (compactSupportTrajectories v hv hsupp x) v :=
  isMIntegralCurve_compactSupportFlow v hv hsupp x

/-- Each actual trajectory is smooth for all real times. -/
theorem contMDiff_compactSupportTrajectories (x : M) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (compactSupportTrajectories v hv hsupp x) :=
  (contMDiff_compactSupportFlow v hv hsupp).comp
    (contMDiff_id.prodMk (contMDiff_const (c := x)))

/-- The whole-trajectory map is measurable for the Borel structure of the path space. -/
theorem measurable_compactSupportTrajectories
    [MeasurableSpace M] [OpensMeasurableSpace M]
    [MeasurableSpace C(ℝ, M)] [BorelSpace C(ℝ, M)] :
    Measurable (compactSupportTrajectories v hv hsupp) :=
  (compactSupportTrajectories v hv hsupp).measurable
end Diffeomorph

