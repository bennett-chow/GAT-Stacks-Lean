import Smoothability.Topology.TangentSpinorChiralOperators
import Smoothability.Topology.TangentSpinorChiralEnergy

/-! Orthogonal chiral splitting in the original completed L2 space. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)
private local instance pairingBundle : FiberBundle (Fin 4 → ℂ) s.spinorCore.Fiber :=
  s.spinorSmoothAtlas

/-- The accepted smooth sesquilinear splitting extends to the original L2 completion. -/
theorem inner_spinorL2_chiralProjections (u v : s.SpinorL2) :
    inner ℂ u v = inner ℂ (s.spinorL2Positive u) (s.spinorL2Positive v) +
      inner ℂ (s.spinorL2Negative u) (s.spinorL2Negative v) := by
  refine s.denseRange_spinorL2Embedding.induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ u v
  intro ψ φ
  rw [s.spinorL2Positive_embedding, s.spinorL2Positive_embedding,
    s.spinorL2Negative_embedding, s.spinorL2Negative_embedding,
    s.inner_spinorL2Embedding, s.inner_spinorL2Embedding, s.inner_spinorL2Embedding]
  exact s.spinorL2Inner_chiralProjections ψ φ

/-- Pairing with an actual positive sector vector retains only the positive projection. -/
theorem inner_spinorL2_positive_subtype (u : s.SpinorL2)
    (v : s.spinorL2PositiveSubspace) :
    inner ℂ u (v : s.SpinorL2) = inner ℂ (s.spinorL2PositiveProjection u) v := by
  rw [s.inner_spinorL2_chiralProjections]
  rw [(s.mem_spinorL2PositiveSubspace_iff v).mp v.property,
    show s.spinorL2Negative (v : s.SpinorL2) = 0 from v.property,
    inner_zero_right, add_zero]
  rfl

/-- Pairing with an actual negative sector vector retains only the negative projection. -/
theorem inner_spinorL2_negative_subtype (u : s.SpinorL2)
    (v : s.spinorL2NegativeSubspace) :
    inner ℂ u (v : s.SpinorL2) = inner ℂ (s.spinorL2NegativeProjection u) v := by
  rw [s.inner_spinorL2_chiralProjections]
  rw [(s.mem_spinorL2NegativeSubspace_iff v).mp v.property,
    show s.spinorL2Positive (v : s.SpinorL2) = 0 from v.property,
    inner_zero_right, zero_add]
  rfl
end Smoothability.TangentSpinLift
