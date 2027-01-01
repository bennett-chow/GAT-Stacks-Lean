import Continuation.DiracAlongCurve.AlongCurve
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Reparameterization of the original covariant derivative along a curve. -/

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem velocityWithin_comp
    {γ : ℝ → M} {α : ℝ → ℝ} {J K : Set ℝ} {t : ℝ}
    (hα : DifferentiableWithinAt ℝ α K t) (hMaps : MapsTo α K J)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ J (α t))
    (hK : UniqueDiffWithinAt ℝ K t) :
    mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ α) K t
        ((NormedSpace.fromTangentSpace t).symm 1) =
      derivWithin α K t • mfderivWithin 𝓘(ℝ, ℝ) I γ J (α t)
        ((NormedSpace.fromTangentSpace (α t)).symm 1) := by
  have hunit (r : ℝ) : (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm (1 : ℝ) =
      (1 : ℝ) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  simpa only [hunit, TauCeti.Manifold.curveVelocityWithin_apply] using
    TauCeti.Manifold.curveVelocityWithin_comp (I := I)
      hα.hasDerivWithinAt hMaps hγ hK

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- The original covariant derivative along a reparameterized field is multiplied by the
canonical within derivative of the reparameterization. Neither parameter set needs a unique
differential: at a degenerate source point both chosen derivatives vanish. -/
theorem derivAlongWithin_comp (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {Z : ∀ r : ℝ, V (γ r)} {α : ℝ → ℝ}
    {J K : Set ℝ} {t : ℝ}
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun r => (⟨γ r, Z r⟩ : TotalSpace F V)) J (α t))
    (hα : DifferentiableWithinAt ℝ α K t) (hMaps : MapsTo α K J) :
    cov.derivAlongWithin (γ ∘ α) (fun r => Z (α r)) K t =
      derivWithin α K t • cov.derivAlongWithin γ Z J (α t) := by
  by_cases hK : UniqueDiffWithinAt ℝ K t
  · let e := trivializationAt F V (γ (α t))
    have he : γ (α t) ∈ e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt F V (γ (α t))
    have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ J (α t) :=
      ((e.mdifferentiableWithinAt_totalSpace_iff I
        (fun r => (⟨γ r, Z r⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ).1
    have hαM : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α K t :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hα
    have hZcomp : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun r => (⟨(γ ∘ α) r, Z (α r)⟩ : TotalSpace F V)) K t :=
      hZ.comp t hαM hMaps
    have hcoord :
        derivWithin (fun r => e.continuousLinearMapAt ℝ ((γ ∘ α) r) (Z (α r))) K t =
          derivWithin α K t •
            derivWithin (fun r => e.continuousLinearMapAt ℝ (γ r) (Z r)) J (α t) := by
      change derivWithin ((fun r => e.continuousLinearMapAt ℝ (γ r) (Z r)) ∘ α) K t = _
      exact derivWithin.scomp t
        (cov.hasDerivWithinAt_coord e he hZ).differentiableWithinAt hα hMaps
    have hvelocity := velocityWithin_comp hα hMaps hγ hK
    rw [cov.derivAlongWithin_eq e (γ := γ ∘ α) (t := t) he hZcomp,
      cov.derivAlongWithin_eq e he hZ, hcoord, hvelocity,
      map_smul, smul_apply, ← smul_add, map_smul]
    rfl
  · rw [cov.derivAlongWithin_eq_zero_of_not_uniqueDiffWithinAt _ _ hK,
      derivWithin_zero_of_not_uniqueDiffWithinAt hK, zero_smul]

end CovariantDerivative
