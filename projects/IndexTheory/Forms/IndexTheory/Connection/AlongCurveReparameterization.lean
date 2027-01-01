import DifferentialGeometry.Geometry.Connection.AlongCurve
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Covariant differentiation under a change of time parameter -/
noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- The within-set chain rule for covariant differentiation along a curve. -/
theorem derivAlongWithin_comp (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {Z : ∀ s, V (γ s)} {β : ℝ → ℝ}
    {J K : Set ℝ} {t b : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) J (β t))
    (hβ : HasDerivWithinAt β b K t) (hmaps : MapsTo β K J)
    (hK : UniqueDiffWithinAt ℝ K t) :
    cov.derivAlongWithin (γ ∘ β) (fun s => Z (β s)) K t =
      b • cov.derivAlongWithin γ Z J (β t) := by
  let e := trivializationAt F V (γ (β t))
  have he : γ (β t) ∈ e.baseSet := mem_baseSet_trivializationAt F V (γ (β t))
  have hγ := ((e.mdifferentiableWithinAt_totalSpace_iff I
    (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ).1
  have hβm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) β K t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hβ.differentiableWithinAt
  have hcomp := hZ.comp t hβm hmaps
  have hc := (cov.hasDerivWithinAt_coord e he hZ).scomp t hβ hmaps
  have hv : mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ β) K t
      ((NormedSpace.fromTangentSpace t).symm 1) =
      b • mfderivWithin 𝓘(ℝ, ℝ) I γ J (β t)
        ((NormedSpace.fromTangentSpace (β t)).symm 1) := by
    rw [mfderivWithin_comp t hγ hβm hmaps hK.uniqueMDiffWithinAt,
      mfderivWithin_eq_fderivWithin, hβ.hasFDerivWithinAt.fderivWithin hK]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.toSpanSingleton_apply]
    simp only [← map_smul, smul_eq_mul, mul_one,
      ContinuousLinearEquiv.apply_symm_apply, one_mul]
  rw [cov.derivAlongWithin_eq (γ := γ ∘ β) (Z := fun s => Z (β s)) e he hcomp]
  dsimp only [Function.comp_def] at hc hv ⊢
  rw [hc.derivWithin hK, hv]
  simp only [map_smul, smul_apply, smul_sub,
    sub_add_cancel, map_smul]
  rw [e.symmL_continuousLinearMapAt he]

end CovariantDerivative
