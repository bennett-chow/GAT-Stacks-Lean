/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiberInverseBranches
import RicciFlow.Geometry.Operator.Gradient.CoordinateInverseDerivative

/-! # Derivative bound for the actual weighted full coordinate fibers

The finite inverse branches of the closed-support fiber determine the derivative
of the actual full-fiber sum. Intrinsic gradients on that same full fiber control
its Euclidean differential. This is the pointwise step after `eq_nab_w_bound`
in Bamler III, arXiv:2009.03243v2.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- Small actual gradient Gram error on the closed support controls the actual
full-fiber derivative by the sum of intrinsic gradient norms on the full fiber.
The weight may have either sign and the unweighted fibers need not be finite. -/
theorem norm_fderiv_finsum_coordinate_fiber_le
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hwc : HasCompactSupport w)
    (hgram : ∀ q ∈ tsupport w, (∑ i, ∑ j,
      |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
        (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ))
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    let Y := fun q => WithLp.toLp 2 (fun i => y i q)
    ‖fderiv ℝ (fun a => ∑ᶠ q : Y ⁻¹' {a}, w q) z‖ ≤
      Real.sqrt 2 * ∑ᶠ q : Y ⁻¹' {z}, Real.sqrt (normGradSqFun g w q) := by
  classical
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)
  have hY : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ Y :=
    L.symm.toContinuousLinearMap.contMDiff.comp (contMDiff_pi_space.mpr hy)
  have hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      Y (tsupport w) := fun q =>
    coordinateMap_isLocalDiffeomorphAt_of_gram_error_le_half g y hy q (hgram q q.property)
  obtain ⟨hK, hb, heq⟩ := hwc.eventuallyEq_finsum_fiber_inverseBranches hY.continuous hloc z
  let K := tsupport w ∩ Y ⁻¹' {z}
  let := hK.fintype
  let h (i : K) := hloc ⟨i, i.property.1⟩
  let F (i : K) := fun a => w ((h i).localInverse a)
  have hd (i : K) : DifferentiableAt ℝ (F i) z := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact (hw.mdifferentiable (by simp) ((h i).localInverse z)).comp z
      (((h i).contMDiffOn_localInverse.contMDiffAt
        ((h i).localInverse.open_source.mem_nhds (hb i).1)).mdifferentiableAt (by simp))
  have hbound (i : K) : ‖fderiv ℝ (F i) z‖ ≤
      Real.sqrt 2 * Real.sqrt (normGradSqFun g w i) := by
    have hg : (∑ a, ∑ b, |g.inner ((h i).localInverse z)
        (gradientFun g (y a) ((h i).localInverse z))
        (gradientFun g (y b) ((h i).localInverse z)) -
          (if a = b then 1 else 0)|) ≤ (1 / 2 : ℝ) := by
      rw [(hb i).2]
      exact hgram i i.property.1
    simpa only [(hb i).2] using
      norm_fderiv_comp_coordinateLocalInverse_le g y hy (h i) w hw (hb i).1 hg
  let b : K → Y ⁻¹' {z} := fun i => ⟨i, i.property.2⟩
  have binj : Function.Injective b := by
    intro i j hij
    apply Subtype.ext
    exact congrArg (fun q : Y ⁻¹' {z} => (q : M)) hij
  have hs : Function.support (fun q : Y ⁻¹' {z} => Real.sqrt (normGradSqFun g w q)) ⊆
      (Finset.univ.image b : Set (Y ⁻¹' {z})) := by
    intro q hq
    have hv : gradFun g w q ≠ 0 := by
      intro hv
      apply hq
      simp only [normGradSqFun, hv, map_zero, Real.sqrt_zero]
    have hqs : (q : M) ∈ tsupport w := support_gradFun_subset g w hv
    exact Finset.mem_image.mpr ⟨⟨q, hqs, q.property⟩, Finset.mem_univ _, rfl⟩
  have hsum : (∑ᶠ q : Y ⁻¹' {z}, Real.sqrt (normGradSqFun g w q)) =
      ∑ i : K, Real.sqrt (normGradSqFun g w i) := by
    rw [finsum_eq_finsetSum_of_support_subset _ hs,
      Finset.sum_image (fun i _ j _ hij => binj hij)]
  change ‖fderiv ℝ (fun a => ∑ᶠ q : Y ⁻¹' {a}, w q) z‖ ≤ _
  rw [heq.fderiv_eq]
  change ‖fderiv ℝ (fun a => ∑ i : K, F i a) z‖ ≤ _
  rw [fderiv_fun_sum (fun i _ => hd i), hsum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hbound i).trans_eq
    (Finset.mul_sum _ _ _).symm)

end DifferentialGeometry.Geometry.Operator
