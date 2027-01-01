/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Volume in the blow-up chart

Measure-theoretic input for the small-ball volume asymptotics in Bamler III, arXiv:2009.03243v2,
proof of `Thm_NN_in_limit` (c).

* `integral_eq_smul_blowup`: for an additive Haar measure `μ`, a linear equivalence `L` and
  `s > 0`, `∫ G dμ = s ^ n |det L|⁻¹ ∫ G(a + s L⁻¹ y) dμ(y)`.
* `chartDensity_mul_setIntegral_modelHaar`: if `‖L w‖² = g_p(w, w)`, then
  `|det L|⁻¹ ρ_p(p) ∫_S f d(modelHaar) = ∫_S f dy` (Lebesgue measure of `EuclideanSpace`), where
  `ρ` is the chart density of `g` in the preferred chart at `p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Topology ENNReal NNReal Manifold ContDiff RealInnerProductSpace

namespace RicciFlow.Analysis.Heat.BlowUp

/-- **Affine change of variables for a Haar measure.** -/
theorem integral_eq_smul_blowup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (G : E → ℝ) (a : E) (L : E ≃L[ℝ] E) {s : ℝ} (hs : 0 < s) :
    ∫ z, G z ∂μ = s ^ Module.finrank ℝ E * |(L : E →L[ℝ] E).det|⁻¹ *
      ∫ y, G (a + s • L.symm y) ∂μ := by
  have hdet : (L.symm : E →L[ℝ] E).det * (L : E →L[ℝ] E).det = 1 := by
    change LinearMap.det _ * LinearMap.det _ = 1
    rw [← LinearMap.det_comp]
    have : ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ₗ ((L : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        LinearMap.id := by
      ext x; simp
    rw [this, LinearMap.det_id]
  have hL0 : (L : E →L[ℝ] E).det ≠ 0 := by
    intro h; rw [h, mul_zero] at hdet; exact zero_ne_one hdet
  have hLs0 : LinearMap.det ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := by
    intro h
    have : (L.symm : E →L[ℝ] E).det = 0 := h
    rw [this, zero_mul] at hdet; exact zero_ne_one hdet
  have hmap : Measure.map L.symm.toHomeomorph.toMeasurableEquiv μ =
      ENNReal.ofReal |(L : E →L[ℝ] E).det| • μ := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hLs0
    have hinv : (LinearMap.det ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E))⁻¹ =
        (L : E →L[ℝ] E).det := by
      have : LinearMap.det ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E) =
          (L.symm : E →L[ℝ] E).det := rfl
      rw [this, inv_eq_of_mul_eq_one_right hdet]
    rw [hinv] at h
    exact h
  have h1 : ∫ y, G (a + s • L.symm y) ∂μ =
      (ENNReal.ofReal |(L : E →L[ℝ] E).det|).toReal • ∫ x, G (a + s • x) ∂μ := by
    rw [← integral_smul_measure, ← hmap, integral_map_equiv]
    rfl
  have h2 : ∫ x, G (a + s • x) ∂μ = |(s ^ Module.finrank ℝ E)⁻¹| • ∫ x, G (a + x) ∂μ :=
    Measure.integral_comp_smul μ (fun x => G (a + x)) s
  have h3 : ∫ x, G (a + x) ∂μ = ∫ x, G x ∂μ := integral_add_left_eq_self G a
  rw [h1, h2, h3, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hs _))]
  have hn : 0 < s ^ Module.finrank ℝ E := pow_pos hs _
  have ha : 0 < |(L : E →L[ℝ] E).det| := abs_pos.mpr hL0
  field_simp

/-- Lebesgue measure does not depend on the presentation of the Borel `σ`-algebra. -/
theorem setIntegral_volume_eq_of_borel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m₁ : MeasurableSpace E) (h₁ : @BorelSpace E _ m₁) (S : Set E) (f : E → ℝ) :
    (letI : MeasurableSpace E := m₁
     letI : BorelSpace E := h₁
     ∫ x in S, f x) =
    (letI : MeasurableSpace E := borel E
     letI : BorelSpace E := ⟨rfl⟩
     ∫ x in S, f x) := by
  have he : m₁ = borel E := h₁.measurable_eq
  subst he
  rfl

/-- Polarization: an isometry onto the Euclidean norm reproduces the inner product. -/
theorem inner_eq_of_norm_sq_eq {V W : Type*} [NormedAddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (B : V → V → ℝ)
    (hBl : ∀ u u' w, B (u + u') w = B u w + B u' w)
    (hBr : ∀ u w w', B u (w + w') = B u w + B u w')
    (hsymm : ∀ u w, B u w = B w u) (L : V →ₗ[ℝ] W) (hL : ∀ w, ‖L w‖ ^ 2 = B w w)
    (u w : V) : B u w = ⟪L u, L w⟫ := by
  have h := hL (u + w)
  rw [map_add, norm_add_sq_real, hL u, hL w, hBl, hBr, hBr, hsymm w u] at h
  linarith

/-- The Gram determinant of the images of the standard basis is `det L ^ 2`. -/
theorem sqrt_det_gram_eq_abs_det {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Real.sqrt (Matrix.of fun j k : Fin m =>
      ⟪L (EuclideanSpace.single j 1), L (EuclideanSpace.single k 1)⟫).det =
      |(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det| := by
  set b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  set A := LinearMap.toMatrix b b
    ((L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
  have hA (i j : Fin m) : A i j = L (EuclideanSpace.single j 1) i := by
    simp [A, b, LinearMap.toMatrix_apply]
  have hG : (Matrix.of fun j k : Fin m =>
      ⟪L (EuclideanSpace.single j 1), L (EuclideanSpace.single k 1)⟫) = A.transpose * A := by
    ext j k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hA, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hG, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  congr 1
  exact LinearMap.det_toMatrix b _

/-- **The model Haar measure against the chart density at the centre.** If
`‖L w‖² = g_p(w, w)`, then `|det L|⁻¹ ρ_p(p) ∫_S f d(modelHaar) = ∫_S f dy`. -/
theorem chartDensity_mul_setIntegral_modelHaar {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = g.inner p w w)
    (S : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    |(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det|⁻¹ *
        chartDensity g p p * ∫ y in S, f y ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) =
      ∫ y in S, f y := by
  have hstd := setIntegral_volume_eq_of_borel (EuclideanSpace ℝ (Fin m)) inferInstance
    inferInstance S f
  let : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  set c : ℝ≥0 := Measure.addHaarScalarFactor (modelHaar (E := EuclideanSpace ℝ (Fin m)))
    (volume : Measure (EuclideanSpace ℝ (Fin m))) with hcdef
  have hinner (u w : EuclideanSpace ℝ (Fin m)) : g.inner p u w = ⟪L u, L w⟫ := by
    exact inner_eq_of_norm_sq_eq (fun u w : EuclideanSpace ℝ (Fin m) => g.inner p u w)
      (fun u u' w => congrArg (· w) ((g.inner p).map_add u u'))
      (fun u w w' => (g.inner p u).map_add w w') (fun u w => g.symm p u w)
      L.toLinearEquiv.toLinearMap hL u w
  have hc : (c : ℝ) * chartDensity g p p =
      |(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det| := by
    have h := modelHaarScalarFactor_mul_chartDensity_self_euclideanSpace (I := 𝓡 m) g p
    rw [← sqrt_det_gram_eq_abs_det L]
    refine h.trans ?_
    congr 2
    ext j k
    exact hinner _ _
  have hμ : modelHaar (E := EuclideanSpace ℝ (Fin m)) = c • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hdet : |(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det| ≠ 0 := by
    rw [← hc]
    have h1 : (0 : ℝ) < c := by
      rw [hcdef]
      exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
    have h2 : 0 < chartDensity g p p := chartDensity_pos g p
      (FiberBundle.mem_baseSet_trivializationAt' p)
    positivity
  rw [hμ, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [hstd]
  have hX : (c : ℝ) * chartDensity g p p ≠ 0 := hc ▸ hdet
  rw [← hc]
  have key : ∀ x : ℝ, ((c : ℝ) * chartDensity g p p)⁻¹ * chartDensity g p p * ((c : ℝ) * x) =
      x := fun x => by
    rw [show ((c : ℝ) * chartDensity g p p)⁻¹ * chartDensity g p p * ((c : ℝ) * x) =
      (((c : ℝ) * chartDensity g p p)⁻¹ * ((c : ℝ) * chartDensity g p p)) * x by ring,
      inv_mul_cancel₀ hX, one_mul]
  rw [key]

end RicciFlow.Analysis.Heat.BlowUp
