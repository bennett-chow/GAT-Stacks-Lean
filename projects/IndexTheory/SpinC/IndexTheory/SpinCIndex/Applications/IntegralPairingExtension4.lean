import IndexTheory.SpinCIndex.Applications.RealPairingComparison4

/-!
# A full real pairing comparison from the original integral classes

Bilinearity and scalar-extension generators suffice. No integral finite
basis, torsion-free quotient, finite generation or natural comparison is
constructed or assumed. The original IntegralH2 and supplied u are retained.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff TensorProduct
namespace IndexTheory.SpinCIndex.Applications
open ProSignatureCarrierConsumer

private theorem realBilinForm_ext_integral_tensors
    {V : Type*} [AddCommGroup V] [Module ℤ V]
    (B C : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] V))
    (h : ∀ x y : V, B ((1 : ℝ) ⊗ₜ[ℤ] x) ((1 : ℝ) ⊗ₜ[ℤ] y) =
      C ((1 : ℝ) ⊗ₜ[ℤ] x) ((1 : ℝ) ⊗ₜ[ℤ] y)) : B = C := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  apply TensorProduct.AlgebraTensorModule.ext
  intro s y
  rw [TensorProduct.tmul_eq_smul_one_tmul r x,
    TensorProduct.tmul_eq_smul_one_tmul s y]
  simp only [map_smul, LinearMap.smul_apply, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- It is enough to compare the actual pairings on the canonical images of
ALL integral classes. The full real comparison follows by scalar extension;
no basis, finite-generation or torsion-free assumption is needed. -/
theorem deRham_pairing_eq_of_integral_pairing4
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (Φ : RealH2 M →ₗ[ℝ] deRhamCohomology (IM := I) (M := M) 2)
    (hIntegral : ∀ x y : Donaldson.IntegralH2 M,
      deRhamTwoFormPairing g o (Φ ((1 : ℝ) ⊗ₜ[ℤ] x)) (Φ ((1 : ℝ) ⊗ₜ[ℤ] y)) =
        (Donaldson.intersectionForm u x y : ℝ)) :
    ∀ a b, deRhamTwoFormPairing g o (Φ a) (Φ b) = realIntersection u a b := by
  have heq : (deRhamTwoFormPairing g o).compl₁₂ Φ Φ = realIntersection u := by
    apply realBilinForm_ext_integral_tensors
    intro x y
    simpa only [LinearMap.compl₁₂_apply, realIntersection_tmul, mul_one] using hIntegral x y
  intro a b
  exact congrArg (fun B : LinearMap.BilinForm ℝ (RealH2 M) => B a b) heq

end IndexTheory.SpinCIndex.Applications
