import IndexTheory.SpinCIndex.ConnectionColumnCurvature
import IndexTheory.SpinCIndex.ComplexOperatorRegularity

/-!
# The actual pulled connection as a smooth complex operator-valued one-form

The connection and its supplied unitary frame determine every value. The frame
regularity needed for complex linearity is required only on the actual parameter
domain. Zero outside that domain is a totalization, with no assertion of global
smoothness. Real smoothness is transferred from the SAME original real column
form, retaining its original operator values and norms.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)
private local instance : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F

private local instance : NormedAddCommGroup (D →L[ℝ] (F →L[ℂ] F)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := D) (F := F →L[ℂ] F) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (D →L[ℝ] (F →L[ℂ] F)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := D) (F := F →L[ℂ] F) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (D →L[ℝ] (F →L[ℝ] F)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := D) (F := F →L[ℝ] F) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (D →L[ℝ] (F →L[ℝ] F)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := D) (F := F →L[ℝ] F) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

variable (cov : CovariantDerivative I F V)
  (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
  (q : ∀ x, V x ≃ₗᵢ[ℂ] F) (Φ : D → M) (s : Set D)
  (hq : ∀ z ∈ s, ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
    (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ z))

/-- The genuine pulled column form, complex-linear in its spinor input and
real-linear in its tangent input. It is totalized by zero outside `s`. -/
def complexPulledColumnConnectionFormOn (z : D) : D →L[ℝ] (F →L[ℂ] F) := by
  classical
  exact if hz : z ∈ s then
    ((complexColumnConnectionForm cov hcomplex q (hq z hz)).comp
      (mfderiv 𝓘(ℝ, D) I Φ z)).comp
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm.toContinuousLinearMap
  else 0

/-- On the actual domain the complex package has exactly the original real
coefficient's values, including its output-column sign. -/
theorem complexPulledColumnConnectionFormOn_apply {z : D} (hz : z ∈ s)
    (v : D) (ξ : F) :
    complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq z v ξ =
      pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ z v ξ := by
  simp only [complexPulledColumnConnectionFormOn, dite_eq_left hz]
  rfl

/-- Its pointwise value is the SAME connection applied to an actual constant-
frame section, along the actual differential of the parameter map. -/
theorem complexPulledColumnConnectionFormOn_eq_cov {z : D} (hz : z ∈ s)
    (v : D) (ξ : F) :
    complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq z v ξ =
      q (Φ z) (cov (fun y => (q y).symm ξ) (Φ z)
        (mfderiv 𝓘(ℝ, D) I Φ z
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v))) := by
  simp only [complexPulledColumnConnectionFormOn, dite_eq_left hz,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  exact complexColumnConnectionForm_apply cov hcomplex q (hq z hz) _ ξ

/-- Restriction of the complex endomorphism scalars returns exactly the
original real one-form on the actual domain. -/
theorem complexPulledColumnConnectionFormOn_restrictScalars {z : D} (hz : z ∈ s) :
    (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).comp
        (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq z) =
      pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ z := by
  ext v ξ
  exact complexPulledColumnConnectionFormOn_apply cov hcomplex q Φ s hq hz v ξ

variable [FiniteDimensional ℝ D]

/-- Local real regularity of the SAME real coefficient gives local real
regularity with values in complex endomorphisms. No off-domain smoothness is used. -/
theorem contDiffAt_complexPulledColumnConnectionFormOn {n : WithTop ℕ∞}
    (hs : IsOpen s) {z : D} (hz : z ∈ s)
    (ha : ContDiffAt ℝ n (pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ) z) :
    ContDiffAt ℝ n (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq) z := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply contMDiffAt_clm_of_pointwise
  intro v
  apply contMDiffAt_complex_clm_of_pointwise
  intro ξ
  apply contMDiffAt_iff_contDiffAt.mpr
  apply ((ha.clm_apply contDiffAt_const).clm_apply contDiffAt_const).congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds hz] with y hy
  exact complexPulledColumnConnectionFormOn_apply cov hcomplex q Φ s hq hy v ξ

/-- The complex field is smooth on the supplied open domain when the
original real field is smooth at every point there. -/
theorem contDiffOn_complexPulledColumnConnectionFormOn {n : WithTop ℕ∞}
    (hs : IsOpen s)
    (ha : ∀ z ∈ s, ContDiffAt ℝ n (pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ) z) :
    ContDiffOn ℝ n (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq) s := by
  intro z hz
  exact (contDiffAt_complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq hs hz
    (ha z hz)).contDiffWithinAt

/-- Differentiation retains the same original first jet after packaging the
endomorphism variable over the complex numbers. All derivatives are real. -/
theorem fderiv_complexPulledColumnConnectionFormOn_apply
    (hs : IsOpen s) {z : D} (hz : z ∈ s)
    (ha : ContDiffAt ℝ 1 (pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ) z)
    (v w : D) (ξ : F) :
    fderiv ℝ (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq) z v w ξ =
      fderiv ℝ (pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ) z v w ξ := by
  let R : (D →L[ℝ] (F →L[ℂ] F)) →L[ℝ] (D →L[ℝ] (F →L[ℝ] F)) :=
    ContinuousLinearMap.compL ℝ D (F →L[ℂ] F) (F →L[ℝ] F)
      (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ)
  have hA := (contDiffAt_complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq
    hs hz ha).differentiableAt (by norm_num)
  have he : (fun y => R (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq y))
      =ᶠ[𝓝 z] pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ := by
    filter_upwards [hs.mem_nhds hz] with y hy
    exact complexPulledColumnConnectionFormOn_restrictScalars cov hcomplex q Φ s hq hy
  have hd : R.comp (fderiv ℝ (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq) z) =
      fderiv ℝ (pulledColumnConnectionForm cov (realUnitaryCoframe q) Φ) z := by
    have hR : HasFDerivAt R R (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq z) :=
      R.hasFDerivAt
    exact (hR.comp z hA.hasFDerivAt).fderiv.symm.trans he.fderiv_eq
  exact congrArg (fun T : D →L[ℝ] (D →L[ℝ] (F →L[ℝ] F)) => T v w ξ) hd

end IndexTheory.SpinCIndex
