/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteEmbedding
import HarmonicMaps.Analysis.Calculus.AntilipschitzDerivative

/-!
# Coarse separation and the finite seed differential

Each actual transition has a uniform lower distance bound on its finite image.
Composition gives a finite-stage lower bound whose derivative remains injective
on the seed tangent directions. The bound grows with the stage and does not
assert quadratic distortion or a nondegenerate limiting parametrization.
-/
open Set Metric EuclideanGeometry
open scoped NNReal ContDiff
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The actual finite composition has lower distance bound `2^n` on the seed.
This bound is intended for finite-stage nondegeneracy. -/
theorem finiteMap_antilipschitz_seed
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ) :
    AntilipschitzWith (2 ^ n) (fun x : L 0 ((c 0 + 2) / 2) => d.finiteMap hF n x) := by
  induction n with
  | zero =>
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [pow_zero, NNReal.coe_one, one_mul, finiteMap, id_eq, Subtype.dist_eq, le_refl]
  | succ n ih =>
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have hstep := d.dist_le_two_mul_dist_squash hF hsmall n
      (mem_image_of_mem (d.finiteMap hF n) x.property)
      (mem_image_of_mem (d.finiteMap hF n) y.property)
    have h := (ih.le_mul_dist x y).trans
      (mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (2 : ℝ≥0) ^ n))
    simpa only [finiteMap, Function.comp_apply, pow_succ, NNReal.coe_mul,
      NNReal.coe_ofNat, mul_assoc] using h

/-- The actual ambient differential, restricted to the seed tangent space,
retains the finite-stage lower bound. Affine coordinates are used only in the
proof; the conclusion is the intrinsic tangent restriction. -/
theorem finiteMap_fderiv_seed_antilipschitz
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    (x : L 0 ((c 0 + 2) / 2)) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : NormedSpace ℝ S.direction := S.direction.normedSpace
    AntilipschitzWith (2 ^ n)
      ((fderiv ℝ (d.finiteMap hF n) (x : E)).comp S.direction.subtypeL) := by
  let S := L 0 ((c 0 + 2) / 2)
  let : NormedSpace ℝ S.direction := S.direction.normedSpace
  let R : S.direction → E := fun v => (x : E) + (v : E)
  have hRmem (v : S.direction) : R v ∈ S := by
    change (x : E) + (v : E) ∈ S
    rw [add_comm]
    exact S.vadd_mem_of_mem_direction v.property x.property
  have hanti : AntilipschitzWith (2 ^ n) (d.finiteMap hF n ∘ R) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro v w
    have h := (d.finiteMap_antilipschitz_seed hF hsmall n).le_mul_dist
      ⟨R v, hRmem v⟩ ⟨R w, hRmem w⟩
    simpa only [Subtype.dist_eq, R, dist_add_left, Function.comp_apply] using h
  have hRdiff : HasFDerivAt R S.direction.subtypeL 0 := by
    exact S.direction.subtypeL.hasFDerivAt.const_add (x : E)
  have hdiff : HasFDerivAt (d.finiteMap hF n) (fderiv ℝ (d.finiteMap hF n) (x : E)) (R 0) := by
    simpa only [R, ZeroMemClass.coe_zero, add_zero] using
      ((d.finiteMap_contDiff hF n).differentiable (by simp) (x : E)).hasFDerivAt
  have hcomp := hdiff.comp (0 : S.direction) hRdiff
  simpa only [Function.comp_apply] using hcomp.antilipschitz hanti

/-- The finite seed parametrization has an injective differential in every
seed tangent direction. No limiting lower bound is asserted. -/
theorem finiteMap_fderiv_seed_injective
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000) (n : ℕ)
    (x : L 0 ((c 0 + 2) / 2)) :
    let S := L 0 ((c 0 + 2) / 2)
    letI : NormedSpace ℝ S.direction := S.direction.normedSpace
    Function.Injective ((fderiv ℝ (d.finiteMap hF n) (x : E)).comp S.direction.subtypeL) :=
  (d.finiteMap_fderiv_seed_antilipschitz hF hsmall n x).injective

end Reifenberg.CutoffData
