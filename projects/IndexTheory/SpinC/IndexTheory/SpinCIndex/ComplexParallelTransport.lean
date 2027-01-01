import IndexTheory.SpinCIndex.ComplexBundleCalculus
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Hom

/-!
# Complex linearity of the original real-base parallel transport

A complex connection makes every constant complex scalar endomorphism parallel.
The existing uniqueness theorem therefore proves complex linearity of the SAME
real parallel transport. The continuous inverse, pointwise values and fiber norm
are retained. Smoothness of the connection and its actual parallel equation stay
explicit; no independently chosen complex transport is introduced.
-/

noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.Realization
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Constant complex scalar multiplication viewed as a real bundle homomorphism. -/
def complexScalarEndomorphism (c : ℂ) (x : M) : V x →L[ℝ] V x :=
  (c • ContinuousLinearMap.id ℂ (V x)).restrictScalars ℝ

/-- Scalar multiplication is smooth in the same complex-linear bundle atlas. -/
theorem contMDiff_complexScalarEndomorphism (c : ℂ) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, complexScalarEndomorphism c x⟩ :
        TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
  intro σ x
  exact contMDiffAt_complex_smul_section (σ.contMDiff x) c

/-- The complex scalar connection rule makes the actual scalar endomorphism
parallel for the induced real hom-bundle connection. -/
theorem homConnection_complexScalarEndomorphism_eq_zero
    (cov : CovariantDerivative I F V)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y) (c : ℂ) :
    HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov
      (complexScalarEndomorphism c) = 0 := by
  let A : Cₛ^∞⟮I; F →L[ℝ] F, (fun y => V y →L[ℝ] V y)⟯ :=
    ⟨complexScalarEndomorphism c, contMDiff_complexScalarEndomorphism c⟩
  ext x u v
  obtain ⟨σ, hσ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := F)
    (V := V) (n := (⊤ : ℕ∞)) x v
  rw [← hσ]
  have h := HomConnectionGen.homBundleCovariantDerivativeGen_apply
    I M F V F V cov cov A σ x u
  change (HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V cov cov A x u)
    (σ x) = 0
  rw [h]
  change cov (c • (σ : ∀ y, V y)) x u - c • cov σ x u = 0
  rw [hcomplex c σ ((σ.contMDiff x).mdifferentiableAt (by simp))]
  simp

/-- Uniqueness of the original transport derives complex linearity from the
original connection rule, including along piecewise smooth curves. -/
theorem parallelTransport_complex_smul
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
      cov (c • σ) y = c • cov σ y)
    {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (P : ∀ t, V (γ t₀) ≃L[ℝ] V (γ t))
    (hP₀ : ∀ v, P t₀ v = v)
    (hP : ∀ v, cov.IsPiecewiseParallelOn γ (fun t => P t v) a b)
    {t : ℝ} (ht : t ∈ Icc a b) (c : ℂ) (v : V (γ t₀)) :
    P t (c • v) = c • P t v := by
  have h := CovariantDerivative.clm_apply_piecewise_parallel_transport cov cov hcov
    (complexScalarEndomorphism c)
    ((contMDiff_complexScalarEndomorphism (I := I) (F := F) (V := V) c).mdifferentiable
      (by simp))
    (homConnection_complexScalarEndomorphism_eq_zero cov hcomplex c)
    ht₀ P P hP₀ hP₀ hP hP ht v
  exact h.symm

section Packaging

variable (cov : CovariantDerivative I F V)
  (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
  (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
    cov (c • σ) y = c • cov σ y)
  {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
  (P : ∀ t, V (γ t₀) ≃L[ℝ] V (γ t))
  (hP₀ : ∀ v, P t₀ v = v)
  (hP : ∀ v, cov.IsPiecewiseParallelOn γ (fun t => P t v) a b)
  {t : ℝ} (ht : t ∈ Icc a b)

/-- Repackage the same real transport as a complex continuous linear equivalence.
Its inverse and values are definitionally those of the supplied original map. -/
def complexParallelTransport : V (γ t₀) ≃L[ℂ] V (γ t) where
  __ := (P t).toEquiv
  map_add' := (P t).map_add
  map_smul' := parallelTransport_complex_smul cov hcov hcomplex ht₀ P hP₀ hP ht
  continuous_toFun := (P t).continuous
  continuous_invFun := (P t).symm.continuous

/-- The complex package preserves the original forward transport exactly. -/
@[simp]
theorem complexParallelTransport_apply (v : V (γ t₀)) :
    complexParallelTransport cov hcov hcomplex ht₀ P hP₀ hP ht v = P t v := rfl

/-- The inverse also remains the supplied original inverse. -/
@[simp]
theorem complexParallelTransport_symm_apply (v : V (γ t)) :
    (complexParallelTransport cov hcov hcomplex ht₀ P hP₀ hP ht).symm v =
      (P t).symm v := rfl

/-- With norm preservation from the same metric-compatible real transport, the
same map is a complex linear isometry. On Hermitian fibers, its inner-product
preservation is `LinearIsometryEquiv.inner_map_map`. -/
def complexParallelTransportIsometry (hnorm : ∀ v, ‖P t v‖ = ‖v‖) :
    V (γ t₀) ≃ₗᵢ[ℂ] V (γ t) where
  __ := (complexParallelTransport cov hcov hcomplex ht₀ P hP₀ hP ht).toLinearEquiv
  norm_map' := hnorm

/-- The unitary package retains the same forward transport. -/
@[simp]
theorem complexParallelTransportIsometry_apply (hnorm : ∀ v, ‖P t v‖ = ‖v‖)
    (v : V (γ t₀)) :
    complexParallelTransportIsometry cov hcov hcomplex ht₀ P hP₀ hP ht hnorm v =
      P t v := rfl

end Packaging

end IndexTheory.SpinCIndex
