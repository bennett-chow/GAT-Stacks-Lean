/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.L2Completion
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Closed L² extensions of the actual differential and codifferential

The actual smooth operators are transported to the dense images of smooth
forms in `FormL2`. Their geometric Green identity becomes Mathlib's
`LinearPMap.IsFormalAdjoint`. Each operator is therefore contained in the
closed Hilbert adjoint of the other, proving closability.

We use Mathlib's operator closure to obtain closed, densely defined extensions.
Smooth forms are cores, and the extensions agree with the actual geometric
operators on them. No norm bound for the differential on L² is asserted.
Equality between minimal closures and maximal adjoints, identification with
covariant H1 domains, and Gaffney or elliptic estimates are separate results.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual exterior derivative on the dense smooth-form subspace of L². -/
def smoothExteriorDerivativeL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FormL2 g k →ₗ.[ℝ] FormL2 g (k + 1) where
  domain := LinearMap.range (toFormL2 g k)
  toFun := ((toFormL2 g (k + 1)).comp (exteriorDerivativeLinearMap (IM := I) k)).comp
    (LinearEquiv.ofInjective (toFormL2 g k) (toFormL2_injective g k)).symm.toLinearMap

/-- The actual Levi-Civita codifferential on the dense smooth-form subspace of L². -/
def smoothCodifferentialL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FormL2 g (k + 1) →ₗ.[ℝ] FormL2 g k where
  domain := LinearMap.range (toFormL2 g (k + 1))
  toFun := ((toFormL2 g k).comp (codifferentialLinear g k)).comp
    (LinearEquiv.ofInjective (toFormL2 g (k + 1)) (toFormL2_injective g (k + 1))).symm.toLinearMap

/-- The partially defined operator agrees with the actual exterior derivative. -/
theorem smoothExteriorDerivativeL2_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    smoothExteriorDerivativeL2 g k ⟨toFormL2 g k α, ⟨α, rfl⟩⟩ =
      toFormL2 g (k + 1) (exteriorDerivative α) := by
  change toFormL2 g (k + 1) (exteriorDerivative
    ((LinearEquiv.ofInjective (toFormL2 g k) (toFormL2_injective g k)).symm
      ((LinearEquiv.ofInjective (toFormL2 g k) (toFormL2_injective g k)) α))) = _
  rw [LinearEquiv.symm_apply_apply]

omit [I.Boundaryless] in
/-- The partially defined operator agrees with the actual codifferential. -/
theorem smoothCodifferentialL2_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1)) :
    smoothCodifferentialL2 g k ⟨toFormL2 g (k + 1) α, ⟨α, rfl⟩⟩ =
      toFormL2 g k (codifferential g α) := by
  change toFormL2 g k (codifferential g
    ((LinearEquiv.ofInjective (toFormL2 g (k + 1)) (toFormL2_injective g (k + 1))).symm
      ((LinearEquiv.ofInjective (toFormL2 g (k + 1)) (toFormL2_injective g (k + 1))) α))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The embedded smooth exterior derivative is densely defined. -/
theorem smoothExteriorDerivativeL2_domain_dense (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Dense ((smoothExteriorDerivativeL2 g k).domain : Set (FormL2 g k)) :=
  toFormL2_denseRange g k

omit [I.Boundaryless] in
/-- The embedded smooth codifferential is densely defined. -/
theorem smoothCodifferentialL2_domain_dense (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Dense ((smoothCodifferentialL2 g k).domain : Set (FormL2 g (k + 1))) :=
  toFormL2_denseRange g (k + 1)

/-- Geometric Green adjointness for the actual densely defined Hilbert-space operators. -/
theorem smoothL2_isFormalAdjoint (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (smoothExteriorDerivativeL2 g k).IsFormalAdjoint (smoothCodifferentialL2 g k) := by
  rintro ⟨a, α, rfl⟩ ⟨b, β, rfl⟩
  rw [smoothExteriorDerivativeL2_apply, smoothCodifferentialL2_apply,
    toFormL2_inner, toFormL2_inner]
  exact l2Pairing_adjoint_pair g k α β

/-- The actual smooth exterior derivative is closable in L². -/
theorem smoothExteriorDerivativeL2_isClosable (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (smoothExteriorDerivativeL2 g k).IsClosable := by
  have hδ := smoothCodifferentialL2_domain_dense g k
  exact (LinearPMap.adjoint_isClosed hδ).isClosable.leIsClosable
    ((smoothL2_isFormalAdjoint g k).symm.le_adjoint hδ)

/-- The actual smooth codifferential is closable in L². -/
theorem smoothCodifferentialL2_isClosable (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (smoothCodifferentialL2 g k).IsClosable := by
  have hd := smoothExteriorDerivativeL2_domain_dense g k
  exact (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable
    ((smoothL2_isFormalAdjoint g k).le_adjoint hd)

/-- The closure in L² of the actual smooth exterior derivative. -/
def exteriorDerivativeL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FormL2 g k →ₗ.[ℝ] FormL2 g (k + 1) := (smoothExteriorDerivativeL2 g k).closure

/-- The closure in L² of the actual smooth codifferential. -/
def codifferentialL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FormL2 g (k + 1) →ₗ.[ℝ] FormL2 g k := (smoothCodifferentialL2 g k).closure

/-- The L² exterior derivative has a closed graph. -/
theorem exteriorDerivativeL2_isClosed (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (exteriorDerivativeL2 g k).IsClosed :=
  (smoothExteriorDerivativeL2_isClosable g k).closure_isClosed

/-- The L² codifferential has a closed graph. -/
theorem codifferentialL2_isClosed (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (codifferentialL2 g k).IsClosed :=
  (smoothCodifferentialL2_isClosable g k).closure_isClosed

/-- Smooth forms are a core for the closed exterior derivative. -/
theorem exteriorDerivativeL2_hasCore (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (exteriorDerivativeL2 g k).HasCore (LinearMap.range (toFormL2 g k)) :=
  (smoothExteriorDerivativeL2 g k).closureHasCore

omit [I.Boundaryless] in
/-- Smooth forms are a core for the closed codifferential. -/
theorem codifferentialL2_hasCore (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (codifferentialL2 g k).HasCore (LinearMap.range (toFormL2 g (k + 1))) :=
  (smoothCodifferentialL2 g k).closureHasCore

/-- Every actual smooth form belongs to the closed differential domain. -/
theorem toFormL2_mem_exteriorDerivativeL2_domain
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
    toFormL2 g k α ∈ (exteriorDerivativeL2 g k).domain :=
  (smoothExteriorDerivativeL2 g k).le_closure.1 ⟨α, rfl⟩

omit [I.Boundaryless] in
/-- Every actual smooth form belongs to the closed codifferential domain. -/
theorem toFormL2_mem_codifferentialL2_domain
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    toFormL2 g (k + 1) α ∈ (codifferentialL2 g k).domain :=
  (smoothCodifferentialL2 g k).le_closure.1 ⟨α, rfl⟩

/-- The closed differential agrees with the geometric derivative on smooth forms. -/
theorem exteriorDerivativeL2_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (hα : toFormL2 g k α ∈ (exteriorDerivativeL2 g k).domain) :
    exteriorDerivativeL2 g k ⟨toFormL2 g k α, hα⟩ =
      toFormL2 g (k + 1) (exteriorDerivative α) := by
  calc
    _ = smoothExteriorDerivativeL2 g k ⟨toFormL2 g k α, ⟨α, rfl⟩⟩ :=
      ((smoothExteriorDerivativeL2 g k).le_closure.2 rfl).symm
    _ = _ := smoothExteriorDerivativeL2_apply g α

omit [I.Boundaryless] in
/-- The closed codifferential agrees with the geometric operator on smooth forms. -/
theorem codifferentialL2_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M (k + 1))
    (hα : toFormL2 g (k + 1) α ∈ (codifferentialL2 g k).domain) :
    codifferentialL2 g k ⟨toFormL2 g (k + 1) α, hα⟩ =
      toFormL2 g k (codifferential g α) := by
  calc
    _ = smoothCodifferentialL2 g k ⟨toFormL2 g (k + 1) α, ⟨α, rfl⟩⟩ :=
      ((smoothCodifferentialL2 g k).le_closure.2 rfl).symm
    _ = _ := smoothCodifferentialL2_apply g α

/-- The closed exterior derivative is densely defined. -/
theorem exteriorDerivativeL2_domain_dense (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Dense ((exteriorDerivativeL2 g k).domain : Set (FormL2 g k)) :=
  (smoothExteriorDerivativeL2_domain_dense g k).mono (smoothExteriorDerivativeL2 g k).le_closure.1

omit [I.Boundaryless] in
/-- The closed codifferential is densely defined. -/
theorem codifferentialL2_domain_dense (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Dense ((codifferentialL2 g k).domain : Set (FormL2 g (k + 1))) :=
  (smoothCodifferentialL2_domain_dense g k).mono (smoothCodifferentialL2 g k).le_closure.1

end DifferentialGeometry.DifferentialForm
