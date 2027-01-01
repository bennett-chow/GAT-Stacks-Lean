import Mathlib.Analysis.Complex.Basic
import DifferentialGeometry.Geometry.Connection.OrthonormalFrame


/-!
# Original connection coefficients acting on output columns

The pinned `coframeConnectionForm` has the sign opposite to the coefficient in
`nabla = partial + a`. This adapter defines that coefficient as its negative
and proves its exact action on original sections. Its complex version is
obtained from the original complex connection rule, with the same values.

The supplied coframe need only be smooth near the point where it is used.
No global smooth frame, radial gauge, curvature formula or second-order
coordinate-operator identity is asserted by these results.
-/

noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

section Real
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

/-- The coefficient for output columns is the NEGATIVE of the pinned coframe
connection form. This sign is fixed by the section derivative formula below. -/
def columnConnectionForm (cov : CovariantDerivative I F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) (x : M) : TangentSpace I x →L[ℝ] F →L[ℝ] F :=
  -cov.coframeConnectionForm q x

/-- Evaluate the coefficient by differentiating an actual constant-frame
section, using the original connection. -/
theorem columnConnectionForm_apply (cov : CovariantDerivative I F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) (w : F) :
    columnConnectionForm cov q x X w = q x (cov (fun y => (q y).symm w) x X) := by
  change -(cov.coframeConnectionForm q x X w) = _
  rw [cov.coframeConnectionForm_apply q hq,
    cov.connector_mfderiv_section ((hq w).mdifferentiableAt (by simp)), neg_neg]

/-- The same original covariant derivative is partial plus the column
coefficient in the supplied coframe. Multiplication acts on the output only. -/
theorem column_covariantDerivative (cov : CovariantDerivative I F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    {σ : ∀ y, V y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x) (X : TangentSpace I x) :
    q x (cov σ x X) = mvfderiv I (fun y => q y (σ y)) x X +
      columnConnectionForm cov q x X (q x (σ x)) := by
  rw [cov.coframe_covariantDerivative q hq hσ X]
  simp only [columnConnectionForm, neg_apply, sub_eq_add_neg]
end Real

section Complex
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)

/-- View the same complex unitary coframe over the reals, retaining its values
and original norm. -/
def realUnitaryCoframe (q : ∀ x, V x ≃ₗᵢ[ℂ] F) (x : M) : V x ≃ₗᵢ[ℝ] F where
  toLinearEquiv := (q x).toLinearEquiv.restrictScalars ℝ
  norm_map' := (q x).norm_map

/-- The original complex connection rule makes the actual column coefficient
complex linear; this is not added as a hypothesis about a new coefficient. -/
theorem columnConnectionForm_complex_smul
    (cov : CovariantDerivative I F V)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    (q : ∀ x, V x ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) (c : ℂ) (w : F) :
    columnConnectionForm cov (realUnitaryCoframe q) x X (c • w) =
      c • columnConnectionForm cov (realUnitaryCoframe q) x X w := by
  rw [columnConnectionForm_apply cov _ hq, columnConnectionForm_apply cov _ hq]
  have hs : (fun y => (realUnitaryCoframe q y).symm (c • w)) =
      c • (fun y => (q y).symm w) := by
    funext y
    exact (q y).symm.map_smul c w
  rw [hs, hcomplex c _ ((hq w).mdifferentiableAt (by simp))]
  exact (q x).map_smul c _


/-- The same coefficient, packaged as a complex continuous endomorphism. -/
def complexColumnConnectionFormAt
    (cov : CovariantDerivative I F V)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    (q : ∀ x, V x ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) : F →L[ℂ] F where
  toFun := columnConnectionForm cov (realUnitaryCoframe q) x X
  map_add' := (columnConnectionForm cov (realUnitaryCoframe q) x X).map_add
  map_smul' c w := columnConnectionForm_complex_smul cov hcomplex q hq X c w
  cont := (columnConnectionForm cov (realUnitaryCoframe q) x X).continuous

variable [FiniteDimensional ℝ E]

/-- The real tangent covector takes values in original complex endomorphisms.
Finite-dimensional continuity packages the existing real-linear dependence. -/
def complexColumnConnectionForm
    (cov : CovariantDerivative I F V)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    (q : ∀ x, V x ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x) :
    TangentSpace I x →L[ℝ] (F →L[ℂ] F) :=
  LinearMap.toContinuousLinearMap {
    toFun := complexColumnConnectionFormAt cov hcomplex q hq
    map_add' := by
      intro X Y
      ext w
      exact congrArg (fun T : F →L[ℝ] F => T w)
        ((columnConnectionForm cov (realUnitaryCoframe q) x).map_add X Y)
    map_smul' := by
      intro c X
      ext w
      exact congrArg (fun T : F →L[ℝ] F => T w)
        ((columnConnectionForm cov (realUnitaryCoframe q) x).map_smul c X) }

/-- The complex package retains the actual constant-frame derivative values. -/
theorem complexColumnConnectionForm_apply
    (cov : CovariantDerivative I F V)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    (q : ∀ x, V x ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) (w : F) :
    complexColumnConnectionForm cov hcomplex q hq X w =
      q x (cov (fun y => (q y).symm w) x X) :=
  columnConnectionForm_apply cov (realUnitaryCoframe q) hq X w

/-- The original first-order connection formula with complex-linear output
coefficients and the same supplied unitary coframe. -/
theorem complexColumn_covariantDerivative
    (cov : CovariantDerivative I F V)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    (q : ∀ x, V x ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    {σ : ∀ y, V y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x) (X : TangentSpace I x) :
    q x (cov σ x X) = mvfderiv I (fun y => q y (σ y)) x X +
      complexColumnConnectionForm cov hcomplex q hq X (q x (σ x)) :=
  column_covariantDerivative cov (realUnitaryCoframe q) hq hσ X

end Complex
end IndexTheory.SpinCIndex
