import IndexTheory.Geometry.CollarColumnAPS

/-!
# Orthogonality of complementary APS spectral boundary conditions

The boundary-value and normal-Dirac conditions use complementary spectral cuts of the same
self-adjoint tangential operator. Completeness of its even and odd eigenmodes makes their
boundary pairing vanish.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.Collar
open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3

private theorem pair4_evenMode (A : FormsY)
    (φ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    pair4 h A (evenModeTuple φ) =
      inner ℝ (evenFormToL2 h (A.1, A.2.2.1)) (evenFormToL2 h φ) := by
  simp only [pair4, evenModeTuple, metricFormL2Inner_zero_right, add_zero,
    inner_evenFormToL2]

private theorem pair4_oddMode (A : FormsY)
    (φ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    pair4 h A (oddModeTuple (evenOddStar h oY φ)) =
      inner ℝ (evenFormToL2 h ((evenOddStar h oY).symm (A.2.1, A.2.2.2)))
        (evenFormToL2 h φ) := by
  simp only [pair4, oddModeTuple, metricFormL2Inner_zero_right, zero_add, add_zero,
    inner_evenFormToL2]
  simpa only [LinearEquiv.apply_symm_apply] using
    metricFormL2Inner_evenOddStar h oY ((evenOddStar h oY).symm (A.2.1, A.2.2.2)) φ

/-- Complementary spectral boundary conditions are orthogonal in the boundary `L²` pairing.
The same eigenbasis and the same spectral cut are used on both sides. -/
theorem pair4_eq_zero_of_complementary_modes (Λ : Set ℝ) (A B : FormsY)
    (hA : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ → pair4 h A ξ = 0)
    (hB : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∉ Λ → pair4 h ξ B = 0) :
    pair4 h A B = 0 := by
  classical
  let EA := evenFormToL2 h (A.1, A.2.2.1)
  let EB := evenFormToL2 h (B.1, B.2.2.1)
  let OA := evenFormToL2 h ((evenOddStar h oY).symm (A.2.1, A.2.2.2))
  let OB := evenFormToL2 h ((evenOddStar h oY).symm (B.2.1, B.2.2.2))
  have he : inner ℝ EA EB = 0 := by
    have hz (i : evenSigIdx h oY) :
        inner ℝ EA (evenSigBasis h oY i) * inner ℝ (evenSigBasis h oY i) EB = 0 := by
      rw [← (evenSigEigenvalue_spec h oY).1 i]
      by_cases hi : evenSigEigenvalue h oY i ∈ Λ
      · have hv := hA _ _ (isBEigen_evenModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi
        rw [pair4_evenMode] at hv
        exact mul_eq_zero_of_left hv _
      · have hv := hB _ _ (isBEigen_evenModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi
        rw [pair4_comm, pair4_evenMode, real_inner_comm] at hv
        exact mul_eq_zero_of_right _ hv
    exact (HilbertBasis.hasSum_inner_mul_inner (evenSigBasis h oY) EA EB).unique
      (by simpa only [hz] using (hasSum_zero : HasSum (fun _ : evenSigIdx h oY => (0 : ℝ)) 0))
  have ho : inner ℝ OA OB = 0 := by
    have hz (i : evenSigIdx h oY) :
        inner ℝ OA (evenSigBasis h oY i) * inner ℝ (evenSigBasis h oY i) OB = 0 := by
      rw [← (evenSigEigenvalue_spec h oY).1 i]
      by_cases hi : evenSigEigenvalue h oY i ∈ Λ
      · have hv := hA _ _ (isBEigen_oddModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi
        rw [pair4_oddMode] at hv
        exact mul_eq_zero_of_left hv _
      · have hv := hB _ _ (isBEigen_oddModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi
        rw [pair4_comm, pair4_oddMode, real_inner_comm] at hv
        exact mul_eq_zero_of_right _ hv
    exact (HilbertBasis.hasSum_inner_mul_inner (evenSigBasis h oY) OA OB).unique
      (by simpa only [hz] using (hasSum_zero : HasSum (fun _ : evenSigIdx h oY => (0 : ℝ)) 0))
  have hs := metricFormL2Inner_evenOddStar h oY
    ((evenOddStar h oY).symm (A.2.1, A.2.2.2))
    ((evenOddStar h oY).symm (B.2.1, B.2.2.2))
  simp only [LinearEquiv.apply_symm_apply] at hs
  change inner ℝ (evenFormToL2 h (A.1, A.2.2.1)) (evenFormToL2 h (B.1, B.2.2.1)) = 0 at he
  change inner ℝ (evenFormToL2 h ((evenOddStar h oY).symm (A.2.1, A.2.2.2)))
    (evenFormToL2 h ((evenOddStar h oY).symm (B.2.1, B.2.2.2))) = 0 at ho
  rw [inner_evenFormToL2] at he ho
  unfold pair4
  linarith

local notation "FormsC" => DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4

/-- Complementary APS conditions make the Green boundary form of `Φ` and `DΦ` integrate to
zero, for either chirality and for any common spectral cut. -/
theorem integralTopForm_slice_diracBoundaryForm_eq_zero
    (Λ : Set ℝ) (Φ : FormsC) (t : ℝ)
    (hΦ : Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus ∨
      Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus)
    (hA : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∈ Λ → pair4 h (slices4 t Φ) ξ = 0)
    (hB : ∀ ξ lam, IsBEigen h oY ξ lam → lam ∉ Λ →
      pair4 h ξ (normals4 t ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h oY)).dirac Φ)) = 0) :
    integralTopForm h oY (slice t (diracBoundaryForm (productMetric h)
      (timeFirstOrientation h oY) Φ ((signatureComplex4 (productMetric h)
        (timeFirstOrientation h oY)).dirac Φ))) = 0 := by
  have hz : slicePairing h Φ ((signatureComplex4 (productMetric h)
      (timeFirstOrientation h oY)).dirac Φ) t = 0 := by
    rw [slicePairing_eq_pair4]
    exact pair4_eq_zero_of_complementary_modes h oY Λ _ _ hA hB
  rw [integralTopForm_slice_diracBoundaryForm]
  change slicePairing h Φ ((signatureComplex4 (productMetric h)
      (timeFirstOrientation h oY)).dirac Φ) t -
    slicePairing h ((signatureComplex4 (productMetric h)
      (timeFirstOrientation h oY)).dirac Φ) Φ t = 0
  rcases hΦ with hΦ | hΦ
  · rw [slicePairing_minus_plus h oY hΦ
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac_mem_minus hΦ), hz]
    ring
  · have he := slicePairing_minus_plus h oY
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac_mem_plus hΦ) hΦ t
    rw [hz] at he ⊢
    linarith

end IndexTheory.Collar
