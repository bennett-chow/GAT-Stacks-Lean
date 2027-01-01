import Continuation.SignatureCompletedStar.ZeroRate

/-! The signed heat diagonal summed in complete finite resolvent eigenspaces. -/
noncomputable section
open DifferentialGeometry Manifold Module.End IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff

namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

/-- The sum of the complete finite eigenspace contributions of the actual starred heat operator
is the tangent-oriented integral signature. An orthonormal basis is chosen independently in
each eigenspace, and the outer net ranges over finite sets of actual eigenvalues. -/
theorem hasSum_starHeat_eigenspace_blocks
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    {κ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap → Type*} [∀ μ, Fintype (κ μ)]
    (b : ∀ μ, OrthonormalBasis (κ μ) ℝ
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))
    (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap =>
      ∑ j, inner ℝ ((b μ j : eigenspace
      (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
        (tensorL2AlternatingProjection g 2).range)
      (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b μ j))))
        (intersectionSignature (tangentOrientedIntegralClass o)
          (tangentOrientedIntegralClass_isFundamental o) : ℝ) := by
  classical
  let R := (twoFormCurvatureShiftedResolvent g).toLinearMap
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  let σ : ℝ := intersectionSignature (tangentOrientedIntegralClass o)
    (tangentOrientedIntegralClass_isFundamental o)
  let D (μ : Eigenvalues R) := ∑ j, inner ℝ
    ((b μ j : eigenspace R μ) : (tensorL2AlternatingProjection g 2).range)
    (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b μ j)))
  change HasSum D σ
  have hzero (μ : Eigenvalues R) (hμ : (μ : ℝ) ≠ c⁻¹) : D μ = 0 := by
    have hrate : (μ : ℝ)⁻¹ - c ≠ 0 := fun h =>
      hμ ((inv_inv (μ : ℝ)).symm.trans (congrArg Inv.inv (sub_eq_zero.mp h)))
    have hpos : 0 < (μ : ℝ)⁻¹ - c := lt_of_le_of_ne
      (twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o μ.property) hrate.symm
    exact sum_star_twoFormHeatSemigroup_positive_eigenspace g o μ hpos (b μ) t ht
  by_cases h : HasEigenvalue R c⁻¹
  · let μ : Eigenvalues R := ⟨c⁻¹, h⟩
    have he : D μ = σ := sum_star_twoFormHeatSemigroup_zero_rate_eq_signature g o (b μ) t ht
    rw [← he]
    exact hasSum_single μ fun η hn => hzero η fun hη => hn (Subtype.ext hη)
  · have hempty : eigenspace R c⁻¹ = ⊥ := not_ne_iff.mp h
    let P := eigenspace R c⁻¹
    let S := (metricHodgeStarResolventEigenspaceTwoForm g o c⁻¹).toLinearMap
    have _ : Subsingleton P := by
      change Subsingleton (eigenspace R c⁻¹)
      rw [hempty]
      infer_instance
    have hs : S = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    have hsig : σ = LinearMap.trace ℝ P S := intersectionSignature_eq_reciprocalShiftStar_trace g o
    have hz : σ = 0 := hsig.trans ((congrArg (LinearMap.trace ℝ P) hs).trans (map_zero _))
    have he : D = 0 := funext fun μ => hzero μ fun hμ => h (hμ ▸ μ.property)
    rw [he, hz]
    exact hasSum_zero

private theorem native_basis_vector {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (T : X →L[ℝ] X) (hc : IsCompactOperator T) (hs : IsSelfAdjoint T)
    (hi : Function.Injective T) (μ : Eigenvalues T.toLinearMap)
    [FiniteDimensional ℝ (eigenspace T.toLinearMap μ)]
    (j : Fin (Module.finrank ℝ (eigenspace T.toLinearMap μ))) :
    injectiveCompactSelfAdjointEigenbasis T hc hs hi ⟨μ, j⟩ =
      (stdOrthonormalBasis ℝ (eigenspace T.toLinearMap μ) j : X) := by
  let i : Σ ν : Eigenvalues T.toLinearMap, Fin (Module.finrank ℝ (eigenspace T.toLinearMap ν)) :=
    ⟨μ, j⟩
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- For the native Hilbert eigenbasis, summing its heat diagonal by complete finite blocks
also gives the original integral intersection signature. -/
theorem hasSum_starHeat_native_eigenbasis_blocks
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) (t : ℝ) (ht : 0 ≤ t) :
    let b := twoFormCurvatureShiftedResolventEigenbasis g
    HasSum (fun μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap =>
      ∑ j, inner ℝ (b ⟨μ, j⟩)
        (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b ⟨μ, j⟩))))
      (intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) : ℝ) := by
  let R := (twoFormCurvatureShiftedResolvent g).toLinearMap
  let _ (μ : Eigenvalues R) : FiniteDimensional ℝ (eigenspace R μ) :=
    twoFormCurvatureShiftedResolvent_eigenspace_finiteDimensional g μ
  let b := fun μ : Eigenvalues R => stdOrthonormalBasis ℝ (eigenspace R μ)
  have hb (μ : Eigenvalues R) (j : Fin (Module.finrank ℝ (eigenspace R μ))) :
      twoFormCurvatureShiftedResolventEigenbasis g ⟨μ, j⟩ =
        (b μ j : (tensorL2AlternatingProjection g 2).range) :=
    native_basis_vector (twoFormCurvatureShiftedResolvent g)
      (twoFormCurvatureShiftedResolvent_isCompactOperator g)
      (twoFormCurvatureShiftedResolvent_isSelfAdjoint g)
      (twoFormCurvatureShiftedResolvent_injective g) μ j
  have h := hasSum_starHeat_eigenspace_blocks g o b t ht
  dsimp only
  simpa only [hb] using h

end Smoothability
