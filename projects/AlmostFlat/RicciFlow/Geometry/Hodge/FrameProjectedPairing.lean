/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameMeanChange
import RicciFlow.Geometry.Hodge.FrameMeanPullback
import RicciFlow.Geometry.Hodge.CodifferentialPullback

/-! # The actual smooth projected Hodge energy and its naturality

This bilinear form uses the genuine complementary projection, ordinary exterior
derivative and geometric codifferential. No connection or torsion smallness is
needed for its definition or naturality. Those enter the separate actual
existence and uniqueness theorem for its stationary correction.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hXframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (hXorth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The actual smooth projected Hodge energy as a real bilinear form. -/
def frameProjectedPairing (k : ℕ) :
    DifferentialForm I M (k + 1) →ₗ[ℝ] DifferentialForm I M (k + 1) →ₗ[ℝ] ℝ :=
  let Qd := (frameMeanComplement g X hXframe hXorth (k + 2)).comp
    (exteriorDerivativeLinearMap (k + 1))
  (l2Pairing g (k + 2)).compl₁₂ Qd Qd +
    (l2Pairing g k).compl₁₂ (codifferentialLinear g k) (codifferentialLinear g k)

/-- The bundled bilinear form is exactly the genuine Q d / delta pairing. -/
theorem frameProjectedPairing_apply {k : ℕ} (α β : DifferentialForm I M (k + 1)) :
    frameProjectedPairing g X hXframe hXorth k α β =
      l2Pairing g (k + 2)
        (frameMeanComplement g X hXframe hXorth (k + 2) (exteriorDerivative α))
        (frameMeanComplement g X hXframe hXorth (k + 2) (exteriorDerivative β)) +
      l2Pairing g k (codifferential g α) (codifferential g β) := rfl

/-- Constant changes between actual full orthonormal frames leave the genuine
smooth variational energy unchanged. -/
theorem frameProjectedPairing_change_frame {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : κ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
    (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
    (A : κ → ι → ℝ) (hY : ∀ i x, Y i x = ∑ j, A i j • X j x)
    {k : ℕ} (α β : DifferentialForm I M (k + 1)) :
    frameProjectedPairing g X hXframe hXorth k α β =
      frameProjectedPairing g Y hYframe hYorth k α β := by
  simp only [frameProjectedPairing_apply,
    frameMeanComplement_change_frame g X Y hXframe hXorth hYframe hYorth A hY]

variable (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
  (Φ : M ≃ₘ⟮I, I⟯ M)
  (hmetric : ∀ x v w,
    g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
  (hXY : ∀ i x, mfderiv I I Φ x (X i x) = Y i (Φ x))

include hmetric hXY in
/-- Genuine isometric pullback identifies the actual smooth mean-zero spaces
of derivative-related frames in every degree. -/
theorem mem_smoothMeanZeroFrameForms_pullback {k : ℕ} (α : DifferentialForm I M k) :
    pullback Φ Φ.contMDiff α ∈ smoothMeanZeroFrameForms g X hXframe hXorth k ↔
      α ∈ smoothMeanZeroFrameForms g Y hYframe hYorth k := by
  rw [mem_smoothMeanZeroFrameForms_iff_projection_eq_zero,
    mem_smoothMeanZeroFrameForms_iff_projection_eq_zero,
    frameMeanProjection_pullback g X Y hXframe hXorth hYframe hYorth Φ hmetric hXY]
  change pullbackLinearEquiv Φ k
    (frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α)) = 0 ↔ _
  rw [← map_zero (pullbackLinearEquiv Φ k)]
  exact (pullbackLinearEquiv Φ k).injective.eq_iff

include hmetric hXY in
/-- Actual smooth isometric pullback preserves the genuine projected Hodge
pairing between derivative-related frames. -/
theorem frameProjectedPairing_pullback {k : ℕ} (α β : DifferentialForm I M (k + 1)) :
    frameProjectedPairing g X hXframe hXorth k
      (pullback Φ Φ.contMDiff α) (pullback Φ Φ.contMDiff β) =
      frameProjectedPairing g Y hYframe hYorth k α β := by
  simp only [frameProjectedPairing_apply, ← exteriorDerivative_pullback,
    frameMeanComplement_pullback g X Y hXframe hXorth hYframe hYorth Φ hmetric hXY,
    codifferential_pullback_of_isometry g Φ hmetric,
    l2Pairing_pullback_of_isometry g Φ hmetric]

end DifferentialGeometry.Geometry.Hodge.Frame
