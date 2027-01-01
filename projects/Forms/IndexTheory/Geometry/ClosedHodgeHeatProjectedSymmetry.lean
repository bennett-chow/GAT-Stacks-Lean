import IndexTheory.Geometry.ClosedHodgeHeatPairing
import IndexTheory.Geometry.WhitneyAugmentedPairing

/-! # Paired symmetry of the projected closed Hodge heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

omit [T2Space M] [CompactSpace M] in
private theorem augPair_chiral_plus {Γ A : FormsM}
    (hΓ : Γ ∈ (signatureComplex4 g o).plus) (x : M) (a : Whitney.FormFibre4 W.n)
    (hA : formVec4 W A x = projPlusW W g o x a) :
    augPair W g x a (formVec4 W Γ x) = tupleInnerAt g x A Γ := by
  rw [augPair_formVec4]
  rw [← fibrePair4_projPlusW W g o hΓ, ← hA, fibrePair4_formVec4]

/-- The positive-time closed heat kernel projected to plus chirality is its
own transpose for the actual augmented Whitney pairing. -/
theorem augPair_closedHodgeHeat_projPlus_symm
    (t : ℝ) (ht : 0 < t) (x y : M) (a b : Whitney.FormFibre4 W.n) :
    augPair W g x a ((closedHodgeHeatKernels W g o).block W t x y (projPlusW W g o y b)) =
      augPair W g y ((closedHodgeHeatKernels W g o).block W t y x (projPlusW W g o x a)) b := by
  obtain ⟨A, hA, hAx⟩ := exists_formVec4_projPlusW W g o a
  obtain ⟨B, hB, hBx⟩ := exists_formVec4_projPlusW W g o b
  have hΓ : closedHodgeHeatColumn g o t ht y B ∈ (signatureComplex4 g o).plus := by
    rw [StarComplex4.Data.mem_plus] at hB ⊢
    rw [← closedHodgeHeatColumn_tau, hB]
  have hΔ : closedHodgeHeatColumn g o t ht x A ∈ (signatureComplex4 g o).plus := by
    rw [StarComplex4.Data.mem_plus] at hA ⊢
    rw [← closedHodgeHeatColumn_tau, hA]
  have hL := augPair_chiral_plus W g o hΓ x a (hAx x)
  have hR := augPair_chiral_plus W g o hΔ y b (hBx y)
  have he := hL.trans ((tupleInnerAt_closedHodgeHeatColumn_symm g o t ht x y A B).trans
    (hR.symm.trans (augPair_symm W g y b _)))
  rw [formVec4_closedHodgeHeatColumn, formVec4_closedHodgeHeatColumn, hAx, hBx] at he
  exact he

/-- Scalar source and output weights transpose together on the actual projected
plus kernel. No boundary or support hypotheses are needed for this identity. -/
theorem augPair_weighted_closedHodgeHeat_projPlus_symm
    (ψ ϕ : M → ℝ) (t : ℝ) (ht : 0 < t) (x y : M) (a b : Whitney.FormFibre4 W.n) :
    augPair W g x a (((ψ x * ϕ y) •
      ((closedHodgeHeatKernels W g o).block W t x y).comp (projPlusW W g o y)) b) =
    augPair W g y (((ϕ y * ψ x) •
      ((closedHodgeHeatKernels W g o).block W t y x).comp (projPlusW W g o x)) a) b := by
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  rw [augPair_closedHodgeHeat_projPlus_symm W g o t ht x y a b]
  ring

omit [T2Space M] [CompactSpace M] in
private theorem augPair_chiral_minus {Γ A : FormsM}
    (hΓ : Γ ∈ (signatureComplex4 g o).minus) (x : M) (a : Whitney.FormFibre4 W.n)
    (hA : formVec4 W A x = projMinusW W g o x a) :
    augPair W g x a (formVec4 W Γ x) = tupleInnerAt g x A Γ := by
  rw [augPair_formVec4]
  rw [← fibrePair4_projMinusW W g o hΓ, ← hA, fibrePair4_formVec4]

/-- The positive-time closed heat kernel projected to minus chirality is its
own transpose for the actual augmented Whitney pairing. -/
theorem augPair_closedHodgeHeat_projMinus_symm
    (t : ℝ) (ht : 0 < t) (x y : M) (a b : Whitney.FormFibre4 W.n) :
    augPair W g x a ((closedHodgeHeatKernels W g o).block W t x y (projMinusW W g o y b)) =
      augPair W g y ((closedHodgeHeatKernels W g o).block W t y x (projMinusW W g o x a)) b := by
  obtain ⟨A, hA, hAx⟩ := exists_formVec4_projMinusW W g o a
  obtain ⟨B, hB, hBx⟩ := exists_formVec4_projMinusW W g o b
  have hΓ : closedHodgeHeatColumn g o t ht y B ∈ (signatureComplex4 g o).minus := by
    rw [StarComplex4.Data.mem_minus] at hB ⊢
    rw [← closedHodgeHeatColumn_tau, hB, map_neg]
  have hΔ : closedHodgeHeatColumn g o t ht x A ∈ (signatureComplex4 g o).minus := by
    rw [StarComplex4.Data.mem_minus] at hA ⊢
    rw [← closedHodgeHeatColumn_tau, hA, map_neg]
  have hL := augPair_chiral_minus W g o hΓ x a (hAx x)
  have hR := augPair_chiral_minus W g o hΔ y b (hBx y)
  have he := hL.trans ((tupleInnerAt_closedHodgeHeatColumn_symm g o t ht x y A B).trans
    (hR.symm.trans (augPair_symm W g y b _)))
  rw [formVec4_closedHodgeHeatColumn, formVec4_closedHodgeHeatColumn, hAx, hBx] at he
  exact he

/-- Scalar source and output weights transpose together on the actual projected
minus kernel. No boundary or support hypotheses are needed for this identity. -/
theorem augPair_weighted_closedHodgeHeat_projMinus_symm
    (ψ ϕ : M → ℝ) (t : ℝ) (ht : 0 < t) (x y : M) (a b : Whitney.FormFibre4 W.n) :
    augPair W g x a (((ψ x * ϕ y) •
      ((closedHodgeHeatKernels W g o).block W t x y).comp (projMinusW W g o y)) b) =
    augPair W g y (((ϕ y * ψ x) •
      ((closedHodgeHeatKernels W g o).block W t y x).comp (projMinusW W g o x)) a) b := by
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  rw [augPair_closedHodgeHeat_projMinus_symm W g o t ht x y a b]
  ring

end IndexTheory.A4Geom
