/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate restrictions and signed affine derivatives

The actual differential and compact support of affine coordinate slices,
and the signed chain rule for an actual affine isometry. Coordinate
permutations are thin specializations of the signed affine rule.
-/

noncomputable section

namespace EuclideanSpace

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual differential of restriction to a first-coordinate level. -/
theorem fderiv_finSucc_slice_apply
    {f : EuclideanSpace ℝ (Fin (d + 1)) → F} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f ((finSuccEquivProd d).symm (t, y)))
    (w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => f ((finSuccEquivProd d).symm (t, z))) y w =
      fderiv ℝ f ((finSuccEquivProd d).symm (t, y))
        ((finSuccEquivProd d).symm (0, w)) := by
  let e := finSuccEquivProd d
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => (t, z))
      ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have hin := e.symm.hasFDerivAt.comp y hp
  have hout := hf.hasFDerivAt.comp y hin
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] F => L w)
    hout.fderiv
  simpa only [e, ContinuousLinearEquiv.coe_coe, Function.comp_def,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using h

/-- Tail coordinate derivatives are the corresponding original ambient
derivatives, including their exact coordinate indices. -/
theorem fderiv_finSucc_slice_single
    {f : EuclideanSpace ℝ (Fin (d + 1)) → F} {t : ℝ}
    {y : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f ((finSuccEquivProd d).symm (t, y))) (i : Fin d) :
    fderiv ℝ (fun z => f ((finSuccEquivProd d).symm (t, z))) y (single i 1) =
      fderiv ℝ f ((finSuccEquivProd d).symm (t, y)) (single i.succ 1) := by
  rw [fderiv_finSucc_slice_apply hf]
  have hdir : (finSuccEquivProd d).symm (0, single i 1) = single i.succ 1 := by
    apply (finSuccEquivProd d).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, finSuccEquivProd_single_succ]
  rw [hdir]

omit [NormedSpace ℝ F] in
/-- A compactly supported function restricts to a compactly supported function
on every closed affine coordinate hyperplane. -/
theorem hasCompactSupport_finSucc_slice
    {f : EuclideanSpace ℝ (Fin (d + 1)) → F} (hf : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun y => f ((finSuccEquivProd d).symm (t, y))) := by
  have hi : Topology.IsClosedEmbedding
      (fun y : EuclideanSpace ℝ (Fin d) => (t, y)) :=
    .of_isEmbedding_isClosedMap (isEmbedding_prodMkRight t) (isClosedMap_prodMk_left t)
  exact hf.comp_isClosedEmbedding
    ((finSuccEquivProd d).symm.toHomeomorph.isClosedEmbedding.comp hi)

end EuclideanSpace
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace EuclideanSpace

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordinary coordinate differentiation under a genuine signed affine frame. -/
theorem fderiv_comp_affineIsometry_single
    (e : EuclideanSpace ℝ (Fin m) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin m))
    {i j : Fin m} (neg : Bool)
    (he : e.linearIsometryEquiv (single i 1) =
      if neg then -single j 1 else single j 1)
    {f : EuclideanSpace ℝ (Fin m) → F} {x : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f (e x)) :
    fderiv ℝ (fun y => f (e y)) x (single i 1) =
      if neg then -fderiv ℝ f (e x) (single j 1)
      else fderiv ℝ f (e x) (single j 1) := by
  let A := e.toContinuousAffineEquiv.toContinuousAffineMap
  have h := hf.hasFDerivAt.comp x A.hasFDerivAt
  have hd : fderiv ℝ (fun y => f (e y)) x = (fderiv ℝ f (e x)).comp A.contLinear :=
    h.fderiv
  rw [hd]
  change fderiv ℝ f (e x) (e.linearIsometryEquiv (single i 1)) = _
  rw [he]
  cases neg
  · rfl
  · exact map_neg _ _

end EuclideanSpace
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace EuclideanSpace

variable {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual coordinate derivative under a coordinate permutation. -/
theorem fderiv_comp_piLpCongrLeft_single
    (σ : Equiv.Perm (Fin m)) {f : EuclideanSpace ℝ (Fin m) → F}
    {x : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x))
    (i : Fin m) :
    fderiv ℝ (fun y => f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ y)) x
      (single i 1) =
      fderiv ℝ f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ x) (single (σ i) 1) := by
  simpa only [Bool.false_eq_true, ↓reduceIte,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv] using
    fderiv_comp_affineIsometry_single
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toAffineIsometryEquiv
      (i := i) (j := σ i) false
      (by simpa only [Bool.false_eq_true, ↓reduceIte,
        LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv] using
          piLpCongrLeft_single σ i (1 : ℝ)) hf

end EuclideanSpace
end
