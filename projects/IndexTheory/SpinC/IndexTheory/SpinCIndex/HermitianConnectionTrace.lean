import IndexTheory.SpinCIndex.ComplexConnectionField
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Hermitian metricity gives the real trace cancellation actually used by
the local index calculation. No complex trace vanishing is asserted, and no
radial gauge or curvature representation is needed for this field identity. -/

noncomputable section
open Bundle DifferentialGeometry Set
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex

/-- A skew-Hermitian complex operator has zero REAL part of its complex trace.
Its complex trace need not vanish. -/
theorem re_trace_eq_zero_of_skew_inner
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : F →L[ℂ] F)
    (hT : ∀ ξ η, inner ℂ (T ξ) η + inner ℂ ξ (T η) = 0) :
    (LinearMap.trace ℂ F T.toLinearMap).re = 0 := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap (stdOrthonormalBasis ℂ F)]
  simp only [Complex.re_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h := congrArg Complex.re (hT (stdOrthonormalBasis ℂ F i) (stdOrthonormalBasis ℂ F i))
  simp only [Complex.add_re, Complex.zero_re] at h
  have hr : (inner ℂ (T (stdOrthonormalBasis ℂ F i)) (stdOrthonormalBasis ℂ F i)).re =
      (inner ℂ (stdOrthonormalBasis ℂ F i) (T (stdOrthonormalBasis ℂ F i))).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [hr] at h
  change (inner ℂ (stdOrthonormalBasis ℂ F i) (T (stdOrthonormalBasis ℂ F i))).re = 0
  linarith

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)
private local instance : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
variable (cov : CovariantDerivative I F V)
  (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
  (hmetric : ∀ (σ ζ : ∀ y, V y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y →
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, ζ z⟩ : TotalSpace F V)) y →
    ∀ X : TangentSpace I y,
      mvfderiv I (fun z => inner ℂ (σ z) (ζ z)) y X =
        inner ℂ (cov σ y X) (ζ y) + inner ℂ (σ y) (cov ζ y X))
  (q : ∀ y, V y ≃ₗᵢ[ℂ] F)

include hmetric

/-- The SAME metric-compatible connection has skew-Hermitian column form in
any supplied smooth unitary coframe. No radial gauge or curvature input occurs. -/
theorem complexColumnConnectionForm_skew_inner {x : M}
    (hq : ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) (ξ η : F) :
    inner ℂ (complexColumnConnectionForm cov hcomplex q hq X ξ) η +
      inner ℂ ξ (complexColumnConnectionForm cov hcomplex q hq X η) = 0 := by
  have h := hmetric (fun y => (q y).symm ξ) (fun y => (q y).symm η)
    ((hq ξ).mdifferentiableAt one_ne_zero) ((hq η).mdifferentiableAt one_ne_zero) X
  have hc : (fun y => inner ℂ ((q y).symm ξ) ((q y).symm η)) =
      fun _ : M => inner ℂ ξ η := funext fun y => (q y).symm.inner_map_map ξ η
  rw [hc, mvfderiv_const, zero_apply] at h
  simp only [complexColumnConnectionForm_apply]
  have hleft : inner ℂ (q x (cov (fun y => (q y).symm ξ) x X)) η =
      inner ℂ (cov (fun y => (q y).symm ξ) x X) ((q x).symm η) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (q x).inner_map_map (cov (fun y => (q y).symm ξ) x X) ((q x).symm η)
  have hright : inner ℂ ξ (q x (cov (fun y => (q y).symm η) x X)) =
      inner ℂ ((q x).symm ξ) (cov (fun y => (q y).symm η) x X) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (q x).inner_map_map ((q x).symm ξ) (cov (fun y => (q y).symm η) x X)
  rw [hleft, hright]
  exact h.symm

/-- Only the real part of the complex trace is cancelled. The original
complex-linear operator and its complex trace are retained. -/
theorem re_trace_complexColumnConnectionForm_eq_zero {x : M}
    (hq : ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) :
    (LinearMap.trace ℂ F (complexColumnConnectionForm cov hcomplex q hq X).toLinearMap).re = 0 :=
  re_trace_eq_zero_of_skew_inner _
    (complexColumnConnectionForm_skew_inner cov hcomplex hmetric q hq X)

/-- The actual pulled column one-form has zero real trace on its supplied
domain, without a choice of radial gauge or a spin-curvature comparison. -/
theorem re_trace_complexPulledColumnConnectionFormOn_eq_zero
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (Φ : D → M) (s : Set D)
    (hq : ∀ z ∈ s, ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ z))
    {z : D} (hz : z ∈ s) (v : D) :
    (LinearMap.trace ℂ F
      (complexPulledColumnConnectionFormOn cov hcomplex q Φ s hq z v).toLinearMap).re = 0 := by
  simp only [complexPulledColumnConnectionFormOn, dite_eq_left hz,
    ContinuousLinearMap.comp_apply]
  exact re_trace_complexColumnConnectionForm_eq_zero cov hcomplex hmetric q (hq z hz) _

end IndexTheory.SpinCIndex
