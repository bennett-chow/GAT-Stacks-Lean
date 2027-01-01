/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.BilinearGaugeResidual

/-! # Ordered tensor coefficients for an explicit inner product

The positive form and frame are explicit arguments. Euclidean frame coordinates
identify the coefficient norm with the Hilbert–Schmidt norm without changing
the norm or topology on the original vector space.
-/

noncomputable section
namespace ContinuousLinearMap
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι]

/-- The full ordered norm of a bilinear tensor in the specified form and frame. -/
def orderedBilinearNorm (g : V →L[ℝ] V →L[ℝ] ℝ) (v : ι → V)
    (B : V →L[ℝ] V →L[ℝ] V) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ k, (g (B (v i) (v j)) (v k)) ^ 2)

private def tensorCoefficients (g : V →L[ℝ] V →L[ℝ] ℝ) (v : ι → V)
    (B : V →L[ℝ] V →L[ℝ] V) : EuclideanSpace ℝ (ι × ι × ι) :=
  WithLp.toLp 2 (fun p => g (B (v p.1) (v p.2.1)) (v p.2.2))

private theorem orderedBilinearNorm_eq_coefficient_norm
    (g : V →L[ℝ] V →L[ℝ] ℝ) (v : ι → V) (B : V →L[ℝ] V →L[ℝ] V) :
    orderedBilinearNorm g v B = ‖tensorCoefficients g v B‖ := by
  simp [EuclideanSpace.norm_eq, tensorCoefficients, orderedBilinearNorm,
    Fintype.sum_prod_type]

theorem orderedBilinearNorm_add_le (g : V →L[ℝ] V →L[ℝ] ℝ) (v : ι → V)
    (B C : V →L[ℝ] V →L[ℝ] V) :
    orderedBilinearNorm g v (B + C) ≤ orderedBilinearNorm g v B + orderedBilinearNorm g v C := by
  have heq : tensorCoefficients g v (B + C) =
      tensorCoefficients g v B + tensorCoefficients g v C := by
    ext p
    simp [tensorCoefficients, map_add]
  simp only [orderedBilinearNorm_eq_coefficient_norm, heq]
  exact norm_add_le _ _

/-- Full tensor transport is exactly isometric when the metric and frame
are transported by the same inverse gauge. No smallness is required. -/
theorem orderedBilinearNorm_gauge_transport (g : V →L[ℝ] V →L[ℝ] ℝ) (v : ι → V)
    (e : V ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) :
    orderedBilinearNorm (g.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
      (fun i => e.symm (v i))
      ((compL ℝ V V V e.symm.toContinuousLinearMap).comp
        (B.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)) =
      orderedBilinearNorm g v B := by
  simp only [orderedBilinearNorm, bilinearComp_apply, comp_apply, compL_apply,
    ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]

private def frameCoordinates (b : Module.Basis ι ℝ V) : V ≃L[ℝ] EuclideanSpace ℝ ι :=
  b.equivFunL.trans (EuclideanSpace.equiv ι ℝ).symm

private theorem frameCoordinates_basis (b : Module.Basis ι ℝ V) (i : ι) :
    frameCoordinates b (b i) = EuclideanSpace.basisFun ι ℝ i := by
  classical
  ext j
  simp [frameCoordinates, EuclideanSpace.basisFun_apply, Finsupp.single_apply, eq_comm]

private theorem frameCoordinates_inner [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (horth : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) (v w : V) :
    inner ℝ (frameCoordinates b v) (frameCoordinates b w) = g v w := by
  let e := (frameCoordinates b).toContinuousLinearMap
  have heq : ((innerSL ℝ).bilinearComp e e).toLinearMap = g.toLinearMap := by
    apply b.ext
    intro i
    have hi : (((innerSL ℝ).bilinearComp e e) (b i)).toLinearMap = (g (b i)).toLinearMap := by
      apply b.ext
      intro j
      change inner ℝ (frameCoordinates b (b i)) (frameCoordinates b (b j)) = _
      rw [frameCoordinates_basis, frameCoordinates_basis]
      exact ((orthonormal_iff_ite.mp (EuclideanSpace.basisFun ι ℝ).orthonormal) i j).trans
        (horth i j).symm
    exact DFunLike.ext _ _ fun u => LinearMap.congr_fun hi u
  exact congrArg (fun f : V →ₗ[ℝ] V →L[ℝ] ℝ => f v w) heq

private def frameTensor (b : Module.Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] V) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (compL ℝ (EuclideanSpace ℝ ι) V (EuclideanSpace ℝ ι)
    (frameCoordinates b).toContinuousLinearMap).comp
    (B.bilinearComp (frameCoordinates b).symm.toContinuousLinearMap
      (frameCoordinates b).symm.toContinuousLinearMap)

private theorem frameTensor_norm [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (g : V →L[ℝ] V →L[ℝ] ℝ)
    (horth : ∀ i j, g (b i) (b j) = if i = j then 1 else 0)
    (B : V →L[ℝ] V →L[ℝ] V) :
    (frameTensor b B).bilinearHilbertSchmidtNorm = orderedBilinearNorm g b B := by
  rw [bilinearHilbertSchmidtNorm_eq_sqrt_coeff_sum (EuclideanSpace.basisFun ι ℝ)
    (EuclideanSpace.basisFun ι ℝ) (EuclideanSpace.basisFun ι ℝ)]
  unfold orderedBilinearNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [← frameCoordinates_basis b i, ← frameCoordinates_basis b j,
    ← frameCoordinates_basis b k]
  change (inner ℝ (frameCoordinates b (B
    ((frameCoordinates b).symm (frameCoordinates b (b i)))
    ((frameCoordinates b).symm (frameCoordinates b (b j)))))
    (frameCoordinates b (b k))) ^ 2 = _
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    frameCoordinates_inner b g horth]

/-- The coefficient norm agrees with the intrinsic ordered Hilbert–Schmidt
norm when the specified form and frame are an inner product and ON basis. -/
theorem orderedBilinearNorm_eq_hilbertSchmidtNorm
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (b : OrthonormalBasis ι ℝ W) (B : W →L[ℝ] W →L[ℝ] W) :
    orderedBilinearNorm (innerSL ℝ) b B = B.bilinearHilbertSchmidtNorm :=
  (bilinearHilbertSchmidtNorm_eq_sqrt_coeff_sum b b b B).symm

/-- The old and new coefficient residual estimates for an explicit metric
form. The second norm uses the actual pulled-back form and inverse frame,
and subtracts the full transported tensor e⁻¹ B₀(e·,e·). -/
theorem orderedBilinearNorm_gauge_residual_le [DecidableEq ι]
    (g : V →L[ℝ] V →L[ℝ] ℝ) (b : Module.Basis ι ℝ V)
    (horth : ∀ i j, g (b i) (b j) = if i = j then 1 else 0)
    (e : V ≃L[ℝ] V) (T B₀ B₁ R : V →L[ℝ] V →L[ℝ] V)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hclose : ∀ v, Real.sqrt (g (e v - v) (e v - v)) ≤ δ * Real.sqrt (g v v))
    (hT : ∀ v w, T v w = B₀ v w + B₁ v w + e.symm (-B₁ v w + R v w)) :
    orderedBilinearNorm g b (T - B₀) ≤
        (δ * orderedBilinearNorm g b B₁ + orderedBilinearNorm g b R) / (1 - δ) ∧
      orderedBilinearNorm (g.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (fun i => e.symm (b i))
        (T - (compL ℝ V V V e.symm.toContinuousLinearMap).comp
          (B₀.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)) ≤
        (((1 + δ) / (1 - δ) ^ 2) - 1) * orderedBilinearNorm g b B₀ +
          (δ * orderedBilinearNorm g b B₁ + orderedBilinearNorm g b R) / (1 - δ) ^ 2 := by
  let c := frameCoordinates b
  let f : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := (c.symm.trans e).trans c
  have hcnorm (v : V) : ‖c v‖ = Real.sqrt (g v v) := by
    rw [norm_eq_sqrt_real_inner, frameCoordinates_inner b g horth]
  have hf (z) : f z = c (e (c.symm z)) := rfl
  have hfi (z) : f.symm z = c (e.symm (c.symm z)) := rfl
  have hc (i) : c (b i) = EuclideanSpace.basisFun ι ℝ i := frameCoordinates_basis b i
  have hcs (i) : c.symm (EuclideanSpace.basisFun ι ℝ i) = b i := by
    rw [← hc, c.symm_apply_apply]
  have hcT (B : V →L[ℝ] V →L[ℝ] V) (z w) :
      frameTensor b B z w = c (B (c.symm z) (c.symm w)) := rfl
  have hfc : ‖f.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖ ≤ δ := by
    apply opNorm_le_bound _ hδ0
    intro z
    change ‖f z - z‖ ≤ δ * ‖z‖
    calc
      ‖f z - z‖ = ‖c (e (c.symm z) - c.symm z)‖ := by rw [map_sub, c.apply_symm_apply, hf]
      _ = Real.sqrt (g (e (c.symm z) - c.symm z) (e (c.symm z) - c.symm z)) := hcnorm _
      _ ≤ δ * Real.sqrt (g (c.symm z) (c.symm z)) := hclose _
      _ = δ * ‖z‖ := by rw [← hcnorm, c.apply_symm_apply]
  have hTc : ∀ z w, frameTensor b T z w =
      frameTensor b B₀ z w + frameTensor b B₁ z w +
        f.symm (-frameTensor b B₁ z w + frameTensor b R z w) := by
    intro z w
    simp only [hcT, hfi, map_add, map_neg, c.symm_apply_apply]
    rw [hT, map_add, map_add]
    simp only [map_add, map_neg]
  obtain ⟨hOld, hNew⟩ := bilinearHilbertSchmidtNorm_gauge_residual_le f
    (frameTensor b T) (frameTensor b B₀) (frameTensor b B₁) (frameTensor b R) hδ hfc hTc
  have hOldNorm : (frameTensor b T - frameTensor b B₀).bilinearHilbertSchmidtNorm =
      orderedBilinearNorm g b (T - B₀) := by
    have heq : frameTensor b T - frameTensor b B₀ = frameTensor b (T - B₀) := by
      ext z w
      simp only [sub_apply, hcT, map_sub]
    rw [heq, frameTensor_norm b g horth]
  have hNewNorm : bilinearHilbertSchmidtNorm
      ((compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
        f.toContinuousLinearMap).comp
        ((frameTensor b T).bilinearComp f.symm.toContinuousLinearMap
          f.symm.toContinuousLinearMap) - frameTensor b B₀) =
      orderedBilinearNorm (g.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (fun i => e.symm (b i))
        (T - (compL ℝ V V V e.symm.toContinuousLinearMap).comp
          (B₀.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)) := by
    rw [bilinearHilbertSchmidtNorm_eq_sqrt_coeff_sum (EuclideanSpace.basisFun ι ℝ)
      (EuclideanSpace.basisFun ι ℝ) (EuclideanSpace.basisFun ι ℝ)]
    unfold orderedBilinearNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [sub_apply, comp_apply, compL_apply, bilinearComp_apply,
      ContinuousLinearEquiv.coe_coe, hf, hfi, hcT, hcs, c.symm_apply_apply,
      e.apply_symm_apply, map_sub]
    rw [← map_sub c, ← hc k, frameCoordinates_inner b g horth]
    simp only [map_sub, sub_apply]
  simpa only [hOldNorm, hNewNorm, frameTensor_norm b g horth] using And.intro hOld hNew

end ContinuousLinearMap
