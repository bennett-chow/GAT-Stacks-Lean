/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Topology.Manifold.InverseFunction
import Mathlib.Analysis.InnerProductSpace.PiL2
import RicciFlow.LinearAlgebra.BilinearForm.FullFrame

/-! # Coordinate local diffeomorphisms from a small Gram error

A full family of actual smooth scalar coordinates with small gradient Gram error
has invertible differential. This is the local-diffeomorphism step following
`eq_nab_w_bound` in Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`, after
centering the Gram-error cutoff at zero. No Jacobian estimate is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- The actual coordinate map is a local diffeomorphism wherever the total
absolute gradient Gram error is at most one half, including dimension zero. -/
theorem coordinateMap_isLocalDiffeomorphAt_of_gram_error_le_half
    (g : SmoothRiemannianMetric I M)
    (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) (p : M)
    (hgram : (∑ i, ∑ j,
      |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
        (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ)) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun x => WithLp.toLp 2 (fun i => y i x)) p := by
  let Y := fun x => WithLp.toLp 2 (fun i => y i x)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)
  have hY : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ Y :=
    L.symm.toContinuousLinearMap.contMDiff.comp (contMDiff_pi_space.mpr hy)
  let A : TangentSpace I p →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    mvfderiv I Y p
  have hcoord (v : TangentSpace I p) (i : Fin (Module.finrank ℝ E)) :
      g.inner p v (gradientFun g (y i) p) = (A v) i := by
    let P : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
    have hc := mvfderiv_comp_apply p
      ((P.contMDiff (n := ∞)).mdifferentiable (by simp) (Y p)) (hY.mdifferentiable (by simp) p) v
    rw [mvfderiv_eq_fderiv, P.fderiv] at hc
    rw [g.symm p v, inner_gradientFun]
    exact hc
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change A v = 0 at hv
    have hb := LinearMap.BilinForm.apply_self_le_two_mul_sum_sq_of_gram_error_le_half
      (g.inner p).toBilinForm (fun i => gradientFun g (y i) p)
      (by simp only [Fintype.card_fin]; rfl) hgram v
    have hz (i : Fin (Module.finrank ℝ E)) :
        g.inner p v (gradientFun g (y i) p) = 0 := by
      rw [hcoord, hv]
      rfl
    simp only [ContinuousLinearMap.toBilinForm_apply, hz, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, mul_zero] at hb
    by_contra hv0
    exact (not_lt_of_ge hb) (g.pos p v hv0)
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by change Module.finrank ℝ E =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))); simp)).mp hinj
  have hinv : A.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsurj), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (Set.mem_univ p) hY.contMDiffOn hinv

end DifferentialGeometry.Geometry.Operator
