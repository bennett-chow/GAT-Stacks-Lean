import IndexTheory.Index.EquivariantImplicitGraph
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linter

/-! Canonical orthogonal right inverses of actual surjective bounded maps.
The source retains its genuine complete Hilbert norm; the target is Banach.
Equivariance is derived from uniqueness in the orthogonal complement. -/
noncomputable section
namespace IndexTheory.Index.EquivariantOrthogonalRightInverse
open Set Filter Topology Metric
open SplitSubmersionLevelSet EquivariantImplicitGraph
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the orthogonal complement of the actual kernel, a preimage is unique. -/
theorem eq_of_orthogonal_of_map_eq (D : E →L[ℝ] F) {x y : E}
    (hx : x ∈ D.kerᗮ) (hy : y ∈ D.kerᗮ) (h : D x = D y) : x = y := by
  have hk : x - y ∈ D.ker := by
    change D (x - y) = 0
    rw [map_sub, h, sub_self]
  have ho := D.kerᗮ.sub_mem hx hy
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (ho (x - y) hk))

/-- Restricting a surjection to the orthogonal complement is bijective. -/
theorem orthogonalRestriction_bijective [CompleteSpace E] (D : E →L[ℝ] F)
    (hD : Function.Surjective D) : Function.Bijective (D.comp D.kerᗮ.subtypeL) := by
  let : CompleteSpace D.ker := D.isClosed_ker.completeSpace_coe
  constructor
  · intro x y h
    exact Subtype.ext (eq_of_orthogonal_of_map_eq D x.property y.property h)
  · intro y
    obtain ⟨x,hx⟩ := hD y
    obtain ⟨k,hk,horth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := D.ker) x
    refine ⟨⟨x - k,horth⟩,?_⟩
    change D (x - k) = y
    change D k = 0 at hk
    rw [map_sub, hk, sub_zero, hx]

/-- Banach inverse theorem on the actual closed orthogonal complement. -/
def orthogonalEquiv [CompleteSpace E] [CompleteSpace F] (D : E →L[ℝ] F)
    (hD : Function.Surjective D) : D.kerᗮ ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofBijective (D.comp D.kerᗮ.subtypeL)
    (LinearMap.ker_eq_bot.mpr (orthogonalRestriction_bijective D hD).1)
    (LinearMap.range_eq_top.mpr (orthogonalRestriction_bijective D hD).2)

/-- The canonical right inverse has image in the actual orthogonal complement. -/
def rightInverse [CompleteSpace E] [CompleteSpace F] (D : E →L[ℝ] F)
    (hD : Function.Surjective D) : F →L[ℝ] E :=
  D.kerᗮ.subtypeL.comp (orthogonalEquiv D hD).symm.toContinuousLinearMap

theorem rightInverse_mem_orthogonal [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℝ] F) (hD : Function.Surjective D) (y : F) :
    rightInverse D hD y ∈ D.kerᗮ :=
  ((orthogonalEquiv D hD).symm y).property

@[simp] theorem apply_rightInverse [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℝ] F) (hD : Function.Surjective D) (y : F) :
    D (rightInverse D hD y) = y :=
  (orthogonalEquiv D hD).apply_symm_apply y

theorem comp_rightInverse [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℝ] F) (hD : Function.Surjective D) :
    D.comp (rightInverse D hD) = ContinuousLinearMap.id ℝ F := by
  ext y
  exact apply_rightInverse D hD y

/-- No equivariance choice is hidden: the orthogonal right inverse is unique. -/
theorem rightInverse_unique [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℝ] F) (hD : Function.Surjective D) (S : F →L[ℝ] E)
    (hS : D.comp S = ContinuousLinearMap.id ℝ F)
    (horth : ∀ y, S y ∈ D.kerᗮ) : S = rightInverse D hD := by
  ext y
  apply eq_of_orthogonal_of_map_eq D (horth y) (rightInverse_mem_orthogonal D hD y)
  rw [apply_rightInverse]
  exact congrArg (fun L : F →L[ℝ] F => L y) hS

/-- Isometric intertwining actions preserve the actual orthogonal complement. -/
theorem action_mem_orthogonal (D : E →L[ℝ] F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hD : ∀ z x, D (U z x) = V z (D x))
    (z : Circle) {x : E} (hx : x ∈ D.kerᗮ) : U z x ∈ D.kerᗮ := by
  apply (D.ker.mem_orthogonal _).mpr
  intro y hy
  have hyinv : U z⁻¹ y ∈ D.ker := by
    change D (U z⁻¹ y) = 0
    change D y = 0 at hy
    rw [hD, hy, map_zero]
  have hyy : U z (U z⁻¹ y) = y := by
    change (U z * U z⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    inner ℝ y (U z x) = inner ℝ (U z (U z⁻¹ y)) (U z x) := by rw [hyy]
    _ = inner ℝ (U z⁻¹ y) x := (U z).inner_map_map _ _
    _ = 0 := hx _ hyinv

/-- Equivariance follows from orthogonal-preimage uniqueness. -/
theorem rightInverse_equivariant [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℝ] F) (hD : Function.Surjective D)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hDU : ∀ z x, D (U z x) = V z (D x)) (z : Circle) (y : F) :
    rightInverse D hD (V z y) = U z (rightInverse D hD y) := by
  apply eq_of_orthogonal_of_map_eq D (rightInverse_mem_orthogonal D hD _)
    (action_mem_orthogonal D U V hDU z (rightInverse_mem_orthogonal D hD y))
  rw [apply_rightInverse, hDU, apply_rightInverse]

/-- A genuine smooth equivariant equation with a surjective derivative produces
its equivariant local graph; its bounded equivariant right inverse is constructed
internally from the actual Hilbert orthogonal complement. -/
theorem exists_equivariant_parametrization_of_surjective [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0 = 0)
    (hD : Function.Surjective (fderiv ℝ f 0))
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x)) :
    let D := fderiv ℝ f 0
    let R := rightInverse D hD
    let P := kernelProjection D R (comp_rightInverse D hD)
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ φ : D.ker → E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      fderiv ℝ φ 0 = D.ker.subtypeL ∧
      (∀ v ∈ ball 0 ε, φ v ∈ ball 0 δ ∧ f (φ v) = 0 ∧ P (φ v) = v) ∧
      (∀ x ∈ ball 0 δ, f x = 0 → φ (P x) = x) ∧
      (∀ z (v : D.ker), v ∈ ball 0 ε → φ (P (U z v)) = U z (φ v)) := by
  have hDU := fderiv_equivariant_at_zero
    ((hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)) U V heq
  exact exists_equivariant_parametrization hs hf h0 hf0
    (rightInverse (fderiv ℝ f 0) hD) (comp_rightInverse _ hD) U V heq
    (rightInverse_equivariant _ hD U V hDU)

end IndexTheory.Index.EquivariantOrthogonalRightInverse
#lint- only unusedArguments simpNF synTaut
