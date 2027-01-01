import IndexTheory.Geometry.CollarColumnAPS

/-! # Spectral cuts tested on the complete boundary eigenbasis -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3

private theorem inner_eq_zero_of_eigenbasis_cut (Λ : Set ℝ)
    (A B : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2)
    (hA : ∀ i, evenSigEigenvalue h oY i ∈ Λ →
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h A) = 0)
    {ell : ℝ} (hB : evenSignatureOperator3 h oY B = ell • B) (hell : ell ∈ Λ) :
    inner ℝ (evenFormToL2 h A) (evenFormToL2 h B) = 0 := by
  have hz (i : evenSigIdx h oY) :
      inner ℝ (evenFormToL2 h A) (evenSigBasis h oY i) *
        inner ℝ (evenSigBasis h oY i) (evenFormToL2 h B) = 0 := by
    by_cases hi : evenSigEigenvalue h oY i ∈ Λ
    · exact mul_eq_zero_of_left
        ((real_inner_comm (evenSigBasis h oY i) (evenFormToL2 h A)).trans (hA i hi)) _
    · have hne : evenSigEigenvalue h oY i ≠ ell := fun he => hi (he.symm ▸ hell)
      have he := evenPair_eq_zero_of_eigen h oY ((evenSigEigenvalue_spec h oY).2.1 i) hB hne
      have hz : inner ℝ (evenSigBasis h oY i) (evenFormToL2 h B) = 0 := by
        rw [← (evenSigEigenvalue_spec h oY).1 i, inner_evenFormToL2]
        exact he
      exact mul_eq_zero_of_right _ hz
  exact (HilbertBasis.hasSum_inner_mul_inner (evenSigBasis h oY)
    (evenFormToL2 h A) (evenFormToL2 h B)).unique
      (by simpa only [hz] using (hasSum_zero : HasSum (fun _ : evenSigIdx h oY => (0 : ℝ)) 0))

/-- Vanishing of the even and odd coefficients in a spectral cut implies orthogonality to
all eigenforms in that cut, not only the chosen basis vectors. -/
theorem pair4_eq_zero_of_eigenbasis_cut (Λ : Set ℝ) (A : FormsY)
    (hA : ∀ i, evenSigEigenvalue h oY i ∈ Λ →
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (A.1,A.2.2.1)) = 0 ∧
      inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h ((evenOddStar h oY).symm (A.2.1,A.2.2.2))) = 0)
    {ξ : FormsY} {ell : ℝ} (hξ : IsBEigen h oY ξ ell) (hell : ell ∈ Λ) :
    pair4 h A ξ = 0 := by
  have he := inner_eq_zero_of_eigenbasis_cut h oY Λ (A.1,A.2.2.1) (ξ.1,ξ.2.2.1)
    (fun i hi => (hA i hi).1) hξ.1 hell
  have hodd : evenSignatureOperator3 h oY ((evenOddStar h oY).symm (ξ.2.1,ξ.2.2.2)) =
      ell • (evenOddStar h oY).symm (ξ.2.1,ξ.2.2.2) := by
    apply (oddSignatureOperator3_eigen_iff h oY _ ell).mp
    simpa only [LinearEquiv.apply_symm_apply] using hξ.2
  have ho := inner_eq_zero_of_eigenbasis_cut h oY Λ
    ((evenOddStar h oY).symm (A.2.1,A.2.2.2))
    ((evenOddStar h oY).symm (ξ.2.1,ξ.2.2.2)) (fun i hi => (hA i hi).2) hodd hell
  have hs := metricFormL2Inner_evenOddStar h oY
    ((evenOddStar h oY).symm (A.2.1,A.2.2.2))
    ((evenOddStar h oY).symm (ξ.2.1,ξ.2.2.2))
  simp only [LinearEquiv.apply_symm_apply] at hs
  rw [inner_evenFormToL2] at he ho
  unfold pair4
  linarith

end IndexTheory.Collar
end
