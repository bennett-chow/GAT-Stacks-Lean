/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Inverse.ScalarSubmersion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Finite-regularity scalar submersion coordinates

The local projection argument adapts the pinned DifferentialGeometry
Analysis/Calculus/Inverse/LocalSubmersion proof (Apache-2.0; attribution and
license in licenses/DifferentialGeometry-Apache-2.0.txt) to its general finite-regularity
inverse theorem. The actual C1 domain class is preserved. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis

/-- A split derivative produces local projection coordinates at any positive
regularity, including C1. -/
theorem exists_localProjection_of_hasRightInverse_of_ne_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞ω} (hk : k ≠ 0) {f : E → F} {U : Set E} {x₀ : E} {f' : E →L[ℝ] F}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hdf : HasFDerivAt f f' x₀) (hsplit : f'.HasRightInverse) :
    ∃ e : OpenPartialHomeomorph E (F × f'.ker),
      x₀ ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ k e e.source ∧ ContDiffOn ℝ k e.symm e.target ∧
      (∀ x, (e x).1 = f x) ∧ (∀ y ∈ e.target, f (e.symm y) = y.1) := by
  let R := hsplit.rightInverse
  have hR : Function.RightInverse R f' := hsplit.rightInverse_rightInverse
  let P := f'.projKerOfRightInverse R hR
  let A := ContinuousLinearEquiv.equivOfRightInverse f' R hR
  let g : E → F × f'.ker := fun x ↦ (f x, P x)
  have hg : ContDiffOn ℝ k g U := hf.prodMk P.contDiff.contDiffOn
  have hd : HasFDerivAt g (A : E →L[ℝ] F × f'.ker) x₀ :=
    hdf.prodMk P.hasFDerivAt
  obtain ⟨e, hxe, heU, he, heinv, heq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv_of_ne_zero
      hk hg hU hx₀ hd
  refine ⟨e, hxe, heU, he, heinv, ?_, ?_⟩
  · intro x
    exact congrArg Prod.fst (heq x)
  · intro y hy
    calc
      f (e.symm y) = (e (e.symm y)).1 := (congrArg Prod.fst (heq (e.symm y))).symm
      _ = y.1 := congrArg Prod.fst (e.right_inv hy)

/-- At any regular point, finite-regularity scalar submersion coordinates have the actual
function as their first coordinate and exactly n remaining Euclidean coordinates.
The inverse has the same regularity on its full open target; the source stays in the given U. -/
theorem exists_scalar_submersion_coordinates_of_ne_zero {n : ℕ} {k : ℕ∞ω} (hk0 : k ≠ 0)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U) (hx : x ∈ U)
    (hdf : fderiv ℝ f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
        (ℝ × EuclideanSpace ℝ (Fin n)),
      x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ k e e.source ∧ ContDiffOn ℝ k e.symm e.target ∧
      (∀ y, (e y).1 = f y) ∧ (∀ y ∈ e.target, f (e.symm y) = y.1) := by
  let L := fderiv ℝ f x
  have hd : HasFDerivAt f L x :=
    (hf.differentiableOn hk0 x hx).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  obtain ⟨e, hxe, heU, he, hei, heq, heqi⟩ :=
    exists_localProjection_of_hasRightInverse_of_ne_zero hk0
      hf hU hx hd (scalar_hasRightInverse_of_ne_zero hdf)
  have hk : Module.finrank ℝ L.ker = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using finrank_scalar_kernel hdf
  let kernelEquiv : L.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hk).some
  let c := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr kernelEquiv
  refine ⟨OpenPartialHomeomorph.trans e c.toHomeomorph.toOpenPartialHomeomorph,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hxe
  · simpa using heU
  · simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    change ContDiffOn ℝ k (c ∘ e) e.source
    exact c.contDiff.comp_contDiffOn he
  · exact hei.comp c.symm.contDiff.contDiffOn (fun y hy => hy.2)
  · intro y
    exact heq y
  · intro y hy
    exact heqi (c.symm y) hy.2

/-- The same construction in ordinary Euclidean coordinates, with coordinate
zero equal to the actual scalar function. This form has the standard volume on
both sides and can be used directly in the Jacobian change-of-variables theorem. -/
theorem exists_scalar_euclidean_coordinates_of_ne_zero {n : ℕ} {k : ℕ∞ω} (hk0 : k ≠ 0)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiffOn ℝ k f U) (hU : IsOpen U) (hx : x ∈ U)
    (hdf : fderiv ℝ f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))),
      x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ k e e.source ∧ ContDiffOn ℝ k e.symm e.target ∧
      (∀ y, e y 0 = f y) ∧ (∀ y ∈ e.target, f (e.symm y) = y 0) := by
  obtain ⟨e, hxe, heU, he, hei, heq, heqi⟩ :=
    exists_scalar_submersion_coordinates_of_ne_zero hk0 hf hU hx hdf
  let c : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans
      ((Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).trans
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm)
  have hc (p : ℝ × EuclideanSpace ℝ (Fin n)) : c p 0 = p.1 := rfl
  have hci (y : EuclideanSpace ℝ (Fin (n + 1))) : (c.symm y).1 = y 0 := by
    rw [← hc, c.apply_symm_apply]
  refine ⟨OpenPartialHomeomorph.trans e c.toHomeomorph.toOpenPartialHomeomorph,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hxe
  · simpa using heU
  · simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    change ContDiffOn ℝ k (c ∘ e) e.source
    exact c.contDiff.comp_contDiffOn he
  · exact hei.comp c.symm.contDiff.contDiffOn (fun y hy => hy.2)
  · intro y
    exact (hc (e y)).trans (heq y)
  · intro y hy
    exact (heqi (c.symm y) hy.2).trans (hci y)

end RicciFlow.Analysis
