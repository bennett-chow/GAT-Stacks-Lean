/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalSubmersion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Scalar submersion coordinates with the actual function as first coordinate -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis

/-- A nonzero scalar derivative has a continuous right inverse. -/
theorem scalar_hasRightInverse_of_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} (hL : L ≠ 0) : L.HasRightInverse := by
  apply ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
  apply LinearMap.range_eq_top.mp
  exact Module.Dual.range_eq_top_of_ne_zero (by
    intro h
    apply hL
    exact ContinuousLinearMap.coe_injective h)

/-- The actual kernel of a nonzero scalar derivative has the expected dimension. -/
theorem finrank_scalar_kernel {n : ℕ}
    {L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} (hL : L ≠ 0) :
    Module.finrank ℝ L.ker = n := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero
    (show L.toLinearMap ≠ 0 from fun h => hL (ContinuousLinearMap.coe_injective h))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h
  exact Nat.add_right_cancel h

/-- At any regular point, smooth scalar submersion coordinates have the actual
function as their first coordinate and exactly n remaining Euclidean coordinates.
The inverse is smooth on its full open target; the source stays in the given U. -/
theorem exists_scalar_submersion_coordinates {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hx : x ∈ U)
    (hdf : fderiv ℝ f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
        (ℝ × EuclideanSpace ℝ (Fin n)),
      x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y, (e y).1 = f y) ∧ (∀ y ∈ e.target, f (e.symm y) = y.1) := by
  let L := fderiv ℝ f x
  have hd : HasFDerivAt f L x :=
    (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  obtain ⟨e, hxe, heU, he, hei, heq, heqi⟩ :=
    DifferentialGeometry.Analysis.exists_localProjection_of_hasRightInverse
      hf hU hx hd (scalar_hasRightInverse_of_ne_zero hdf)
  have hk : Module.finrank ℝ L.ker = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using finrank_scalar_kernel hdf
  let k : L.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hk).some
  let c := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr k
  refine ⟨OpenPartialHomeomorph.trans e c.toHomeomorph.toOpenPartialHomeomorph,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hxe
  · simpa using heU
  · simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    change ContDiffOn ℝ ∞ (c ∘ e) e.source
    exact c.contDiff.comp_contDiffOn he
  · exact hei.comp c.symm.contDiff.contDiffOn (fun y hy => hy.2)
  · intro y
    exact heq y
  · intro y hy
    exact heqi (c.symm y) hy.2

/-- The same construction in ordinary Euclidean coordinates, with coordinate
zero equal to the actual scalar function. This form has the standard volume on
both sides and can be used directly in the Jacobian change-of-variables theorem. -/
theorem exists_scalar_euclidean_coordinates {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hx : x ∈ U)
    (hdf : fderiv ℝ f x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))),
      x ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y, e y 0 = f y) ∧ (∀ y ∈ e.target, f (e.symm y) = y 0) := by
  obtain ⟨e, hxe, heU, he, hei, heq, heqi⟩ :=
    exists_scalar_submersion_coordinates hf hU hx hdf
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
    change ContDiffOn ℝ ∞ (c ∘ e) e.source
    exact c.contDiff.comp_contDiffOn he
  · exact hei.comp c.symm.contDiff.contDiffOn (fun y hy => hy.2)
  · intro y
    exact (hc (e y)).trans (heq y)
  · intro y hy
    exact (heqi (c.symm y) hy.2).trans (hci y)

end RicciFlow.Analysis
