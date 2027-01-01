/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.L2Pairing
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The Hilbert completion of the actual smooth-form L² pairing

A metric-tagged copy of smooth forms carries the positive normalized L² pairing.
Mathlib's uniform completion gives a real Hilbert space in every form degree.
The map from actual smooth forms is linear, injective, has dense range, and
preserves the geometric integral pairing exactly.

The separate type copy prevents changing the existing topology of smooth
sections or any norm on the alternating-tensor fibers. This completion is built
from the geometric pairing; identification with measurable bundle L² sections
and covariant H1 spaces remains separate.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Smooth forms tagged by the metric that determines their L² norm. -/
def SmoothL2Form (_g : SmoothRiemannianMetric I M) (k : ℕ) := DifferentialForm I M k

namespace SmoothL2Form
variable (g : SmoothRiemannianMetric I M) (k : ℕ)
instance : AddCommGroup (SmoothL2Form g k) :=
  inferInstanceAs (AddCommGroup (DifferentialForm I M k))
instance : Module ℝ (SmoothL2Form g k) := inferInstanceAs (Module ℝ (DifferentialForm I M k))

/-- The algebraic identification with the actual smooth differential forms. -/
def equiv : SmoothL2Form g k ≃ₗ[ℝ] DifferentialForm I M k := LinearEquiv.refl ℝ _

/-- The positive inner-product core from actual Riemannian integration. -/
instance innerProductSpaceCore : InnerProductSpace.Core ℝ (SmoothL2Form g k) where
  inner α β := l2Pairing g k (equiv g k α) (equiv g k β)
  conj_inner_symm α β := l2Pairing_symm g (equiv g k β) (equiv g k α)
  re_inner_nonneg α := l2Pairing_self_nonneg g (equiv g k α)
  add_left α β γ := by simp only [map_add, LinearMap.add_apply]
  smul_left α β c := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rfl
  definite α h := (equiv g k).injective (by
    simpa only [map_zero] using (l2Pairing_self_eq_zero_iff g (equiv g k α)).mp h)

instance : NormedAddCommGroup (SmoothL2Form g k) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
instance : InnerProductSpace ℝ (SmoothL2Form g k) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (SmoothL2Form g k))

/-- The metric-tagged inner product is the actual geometric L² pairing. -/
theorem inner_eq (α β : SmoothL2Form g k) :
    ⟪α, β⟫_ℝ = l2Pairing g k (equiv g k α) (equiv g k β) := rfl
end SmoothL2Form

/-- The real Hilbert completion of smooth forms with the actual L² norm. -/
abbrev FormL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  UniformSpace.Completion (SmoothL2Form g k)

/-- The canonical linear embedding of actual smooth forms into the L² completion. -/
def toFormL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] FormL2 g k :=
  (UniformSpace.Completion.toComplₗᵢ.toLinearMap).comp (SmoothL2Form.equiv g k).symm.toLinearMap

/-- The canonical embedding preserves the actual geometric pairing. -/
theorem toFormL2_inner (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M k) :
    ⟪toFormL2 g k α, toFormL2 g k β⟫_ℝ = l2Pairing g k α β :=
  UniformSpace.Completion.inner_coe _ _

/-- A smooth form is determined by its image in the L² completion. -/
theorem toFormL2_injective (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (toFormL2 g k) :=
  (UniformSpace.Completion.coe_injective _).comp (SmoothL2Form.equiv g k).symm.injective

/-- Actual smooth forms are dense in their L² completion. -/
theorem toFormL2_denseRange (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DenseRange (toFormL2 g k) := by
  change Dense (Set.range (toFormL2 g k))
  have hr : Set.range (toFormL2 g k) =
      Set.range ((↑) : SmoothL2Form g k → FormL2 g k) := by
    ext x
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨(SmoothL2Form.equiv g k).symm α, rfl⟩
    · rintro ⟨α, rfl⟩
      exact ⟨SmoothL2Form.equiv g k α, rfl⟩
  rw [hr]
  exact UniformSpace.Completion.denseRange_coe

/-- The completed norm squared is exactly the integrated normalized squared norm. -/
theorem toFormL2_norm_sq (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    ‖toFormL2 g k α‖ ^ 2 = l2Pairing g k α α := by
  rw [← real_inner_self_eq_norm_sq, toFormL2_inner]
end DifferentialGeometry.DifferentialForm
