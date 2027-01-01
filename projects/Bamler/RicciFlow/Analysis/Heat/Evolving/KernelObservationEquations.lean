/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationCoefficients
import RicciFlow.Analysis.Heat.Evolving.EventualCoreRestriction
import RicciFlow.Analysis.Heat.Evolving.CoreForward
import RicciFlow.Analysis.Heat.Evolving.CoreBackwardChart

/-! # Both actual equations of the retained original sequence on a fixed box -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- All sufficiently late actual scalar approximants satisfy both original
coordinate equations on the same fixed derivative domain. The adjoint coefficient
is the original volume rate, and the two original outer time faces are retained. -/
theorem eventual_cylinder_equations (B : KernelObservationBox I M a b)
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i)) :
    let e := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
    let f i := kernelUncurry (A i).pullbackKernel ∘ B.pointMap
    ∀ᶠ i in atTop, ∀ w ∈ B.derivativeDomain,
      cylinderOperator B.later b e (B.laterPrincipal g) (B.laterDrift g)
        (fun t x => f i ((t, x), w.2)) w.1.1 w.1.2 = 0 ∧
      cylinderOperator (-B.earlier) (-a) e (B.earlierPrincipal g) (B.earlierDrift g)
        (fun t x => f i (w.1, (t, x))) w.2.1 w.2.2 =
          B.earlierPotential g w.2.1 w.2.2 * f i w := by
  dsimp only
  obtain ⟨n, hn⟩ := eventually_restrict_closed_kernel_cores L A hcover B.source B.compactClosure
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨hU, Y, hY, hYe, Φ, hΦ, hinv, hmetric, hkernel⟩ := hn i hi
  have heq : kernelUncurry (A i).pullbackKernel ∘ B.pointMap =
      (fun w => (A i).kernel
        (Φ ((extChartAt I B.laterChart).symm ((toEuclidean (E := E)).symm w.1.2))).val w.1.1
        (Φ ((extChartAt I B.earlierChart).symm ((toEuclidean (E := E)).symm w.2.2))).val
          (-w.2.1)) := by
    funext w
    exact hkernel _ _ _ _
  rw [heq]
  intro w hw
  have hgap := B.earlier_lt_buffer.trans (B.buffers_separated.trans B.buffer_lt_later)
  constructor
  · exact later_core_cylinder_equation g (A i).metric (s := -w.2.1) B.later_lt_b (A i).isKernel
      (by linarith [hw.2.1.2]) (by linarith [hw.2.1.1]) le_rfl
      B.source Y Φ (fun t _ => hmetric t)
      (Φ ((extChartAt I B.earlierChart).symm ((toEuclidean (E := E)).symm w.2.2))).val
      B.laterChart (parabolicPoint w.1.1 w.1.2) hw.1.1 hw.1.2
  · exact earlier_core_backward_cylinder_equation g (A i).metric
      (T := w.1.1) (c := -B.earlier) (d := -a)
      (B.a_lt_earlier.trans (hgap.trans B.later_lt_b)) (neg_lt_neg B.a_lt_earlier)
      (A i).locallySmooth (A i).isKernel hw.1.1.2 (by simp)
      (by linarith [hw.1.1.1]) B.source Y Φ (fun t _ => hmetric t)
      (Φ ((extChartAt I B.laterChart).symm ((toEuclidean (E := E)).symm w.1.2))).val
      B.earlierChart (parabolicPoint w.2.1 w.2.2) hw.2.1 hw.2.2

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
