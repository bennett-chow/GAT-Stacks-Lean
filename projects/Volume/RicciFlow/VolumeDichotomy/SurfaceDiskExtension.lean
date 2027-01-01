/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.EmbeddedBallStraightening
import DifferentialGeometry.Topology.Manifold.CompactLocalDiffeomorph

/-! # Extending a smooth disk chart to an ambient diffeomorphism

The pinned embedded-ball straightening theorem straightens the entire closed
ball to an invertible affine map. Composing its inverse with that affine map
extends the given chart exactly on the closed ball, in either orientation.
-/
set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Manifold
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth partial diffeomorphism defined on a neighborhood of a closed
ball agrees there with a global smooth diffeomorphism. -/
theorem exists_diffeomorph_eqOn_closedBall_of_partialDiffeomorph
    (φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    {r : ℝ} (hr : 0 < r) (hsource : closedBall (0 : E) r ⊆ φ.source) :
    ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      EqOn (e : E → E) (φ : E → E) (closedBall 0 r) := by
  obtain ⟨A, ε, F, _, hε, _, hstraight, _⟩ :=
    exists_diffeomorph_straightening_embedded_closedBall φ hr hsource
      isOpen_univ (subset_univ _)
  let S : E ≃L[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E ε hε.ne').toContinuousLinearEquiv
  let L := (A.trans S).toDiffeomorph.trans
    (DifferentialGeometry.Topology.translateDiffeomorph (φ 0))
  refine ⟨L.trans F.symm, ?_⟩
  intro x hx
  apply F.injective
  change F (F.symm (L x)) = F (φ x)
  rw [F.apply_symm_apply, hstraight x hx]
  rfl

/-- Injectivity on the closed ball and local smooth invertibility at its
points suffice; no separately supplied common injective neighborhood is needed. -/
theorem exists_diffeomorph_eqOn_closedBall_of_injOn_of_localDiffeomorph
    {f : E → E} {r : ℝ} (hr : 0 < r)
    (hinj : InjOn f (closedBall (0 : E) r))
    (hloc : ∀ x ∈ closedBall (0 : E) r,
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x) :
    ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      EqOn (e : E → E) f (closedBall 0 r) := by
  obtain ⟨φ, hsource, _, hφ⟩ := exists_partialDiffeomorph_of_injOn_compact
    (isCompact_closedBall (0 : E) r) hinj hloc isOpen_univ (subset_univ _)
  obtain ⟨e, he⟩ := exists_diffeomorph_eqOn_closedBall_of_partialDiffeomorph φ hr hsource
  refine ⟨e, ?_⟩
  intro x hx
  exact (he hx).trans (congrFun hφ x)

end RicciFlow.VolumeDichotomy
