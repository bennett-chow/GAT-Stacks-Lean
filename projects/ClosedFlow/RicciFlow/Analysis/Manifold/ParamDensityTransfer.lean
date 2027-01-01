/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration

/-! # Riemannian volume under an injective immersion of equal dimension

Let `ψ : E → N` and `f : E → M` be `C¹` on an open set `U` of the model space and injective
on a measurable `T ⊆ U`. The area formula (`lintegral_image_eq_lintegral_paramDensity_mul`)
writes integrals over `ψ '' T` and over `f '' T` as integrals over `T` against the parametric
densities `√det(ψ^* h)` and `√det(f^* g)`. Hence
(`setLIntegral_image_eq_of_paramDensity`) two integrands agree in integral as soon as they
agree on `T` after multiplication with these densities.

For `f = φ ∘ ψ`, with `ψ` an immersion (`paramDensity_pos_of_injective`), this is the change
of variables for the Riemannian volume under an injective immersion `φ : N → M` of equal
dimension: `vol_g (φ '' A) = ∫_A J dvol_h`, with `J ∘ ψ = √det(f^* g) / √det(ψ^* h)`
(`riemannianVolumeMeasure_image_eq_setLIntegral_jacobian`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Matrix

namespace RicciFlow.Analysis.Manifold.ParamDensityTransfer

section Gram

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {ι : Type*} [Finite ι]

/-- The Gram matrix of a linearly independent family for a symmetric positive definite
bilinear form is positive definite. -/
theorem gram_posDef (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) {b : ι → V} (hb : LinearIndependent ℝ b) :
    (Matrix.of fun i j => B (b i) (b j)).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply, star_trivial]
    exact hsymm _ _
  · have hv : (∑ i, c i • b i) ≠ 0 := by
      intro h0
      exact hc (funext fun i => (Fintype.linearIndependent_iff.mp hb c h0 i))
    have h := hpos _ hv
    have e : B (∑ i, c i • b i) (∑ j, c j • b j) =
        star c ⬝ᵥ ((Matrix.of fun i j => B (b i) (b j)) *ᵥ c) := by
      simp only [map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
        Matrix.of_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm (b j) (b i)]
      ring
    rwa [← e]

end Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The parametric density is nonnegative. -/
theorem paramDensity_nonneg (g : SmoothRiemannianMetric I M) (Ψ : E → M) (w : E) :
    0 ≤ paramDensity (I := I) g Ψ w :=
  Real.sqrt_nonneg _

/-- The parametric Gram matrix at a point where the differential is injective is positive
definite. -/
theorem paramGramMatrix_posDef_of_injective (g : SmoothRiemannianMetric I M) (Ψ : E → M)
    {w : E} (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) I Ψ w)) :
    (paramGramMatrix (I := I) g Ψ w).PosDef := by
  have hli : LinearIndependent ℝ
      (fun i => mfderiv 𝓘(ℝ, E) I Ψ w (Tensor.Coordinates.chartModelBasis E i)) := by
    change LinearIndependent ℝ
      ((mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap ∘ Tensor.Coordinates.chartModelBasis E)
    exact (Tensor.Coordinates.chartModelBasis E).linearIndependent.map'
      (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  exact gram_posDef (g.inner (Ψ w)) (g.symm (Ψ w)) (g.pos (Ψ w)) hli

/-- The parametric density at a point where the differential is injective is positive. -/
theorem paramDensity_pos_of_injective (g : SmoothRiemannianMetric I M) (Ψ : E → M) {w : E}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, E) I Ψ w)) :
    0 < paramDensity (I := I) g Ψ w :=
  Real.sqrt_pos.mpr (paramGramMatrix_posDef_of_injective g Ψ hinj).det_pos

variable [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace E' := borel E'
private local instance : BorelSpace E' := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The linear identification of model spaces of equal dimension carrying the model basis to
the model basis. -/
def modelEquiv (hd : Module.finrank ℝ E = Module.finrank ℝ E') : E ≃L[ℝ] E' :=
  ((Tensor.Coordinates.chartModelBasis E).equiv (Tensor.Coordinates.chartModelBasis E')
    (finCongr hd)).toContinuousLinearEquiv

/-- `modelEquiv` carries the model basis to the model basis. -/
theorem modelEquiv_basis (hd : Module.finrank ℝ E = Module.finrank ℝ E') (a) :
    modelEquiv hd (Tensor.Coordinates.chartModelBasis E a) =
      Tensor.Coordinates.chartModelBasis E' (finCongr hd a) := by
  change (Tensor.Coordinates.chartModelBasis E).equiv (Tensor.Coordinates.chartModelBasis E')
    (finCongr hd) (Tensor.Coordinates.chartModelBasis E a) = _
  rw [Module.Basis.equiv_apply]

/-- `modelEquiv` carries the model Haar measure to the model Haar measure. -/
theorem map_modelEquiv_modelHaar (hd : Module.finrank ℝ E = Module.finrank ℝ E') :
    Measure.map (modelEquiv hd) (modelHaar (E := E)) = modelHaar (E := E') := by
  let b := Tensor.Coordinates.chartModelBasis E
  let b' := Tensor.Coordinates.chartModelBasis E'
  change Measure.map (modelEquiv hd) b.addHaar = b'.addHaar
  rw [Module.Basis.map_addHaar b (modelEquiv hd)]
  change (b.map (b.equiv b' (finCongr hd))).addHaar = _
  rw [Module.Basis.map_equiv, Module.Basis.addHaar_reindex]

/-- **Transfer of set integrals through two parametrizations.** Let `ψ : E' → N` be `C¹` on
an open `U'` and injective on a measurable `T ⊆ U'`, and let `f : E → M` be `C¹` on an open
`U ⊇ e⁻¹ T` and injective on `e⁻¹ T`, for a linear identification `e : E ≃ E'` preserving
the model Haar measures. If the integrands `u` on `M` and `w` on `N` agree on `e⁻¹ T` after
multiplication with the parametric densities, their integrals over `f '' e⁻¹ T` and `ψ '' T`
agree. -/
theorem setLIntegral_image_eq_of_paramDensity (e : E ≃L[ℝ] E')
    (he : Measure.map e (modelHaar (E := E)) = modelHaar (E := E'))
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {f : E → M}
    {ψ : E' → N} {U : Set E} {U' T : Set E'} (hU : IsOpen U) (hU' : IsOpen U')
    (hT : MeasurableSet T) (hTU : e ⁻¹' T ⊆ U) (hTU' : T ⊆ U')
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U) (hψ : ContMDiffOn 𝓘(ℝ, E') J 1 ψ U')
    (hfi : InjOn f (e ⁻¹' T)) (hψi : InjOn ψ T) (u : M → ℝ≥0∞)
    (hu : AEMeasurable u ((riemannianVolumeMeasure I M g).restrict (f '' (e ⁻¹' T))))
    (w : N → ℝ≥0∞) (hw : AEMeasurable w ((riemannianVolumeMeasure J N h).restrict (ψ '' T)))
    (hpt : ∀ z ∈ e ⁻¹' T, ENNReal.ofReal (paramDensity (I := I) g f z) * u (f z) =
      ENNReal.ofReal (paramDensity (I := J) h ψ (e z)) * w (ψ (e z))) :
    ∫⁻ y in f '' (e ⁻¹' T), u y ∂riemannianVolumeMeasure I M g =
      ∫⁻ x in ψ '' T, w x ∂riemannianVolumeMeasure J N h := by
  have hTe : MeasurableSet (e ⁻¹' T) := e.continuous.measurable hT
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [lintegral_image_eq_lintegral_paramDensity_mul g hU hTe hTU hf hfi u hu,
    lintegral_image_eq_lintegral_paramDensity_mul h hU' hT hTU' hψ hψi w hw, ← he,
    hemb.restrict_map, hemb.lintegral_map]
  exact setLIntegral_congr_fun hTe hpt

/-- **Riemannian volume under an injective immersion of equal dimension.** Let `ψ : E' → N`
parametrize `ψ '' T` (`C¹`, injective, positive parametric density), let `e : E ≃ E'`
preserve the model Haar measures, and let `φ : N → M` be such that `f = φ ∘ ψ ∘ e` is `C¹`
on `U ⊇ e⁻¹ T` and injective on `e⁻¹ T`. If `Jac (ψ (e z))` is the quotient of the
parametric densities `√det(f^* g)(z) / √det(ψ^* h)(e z)`, then
`vol_g (φ '' (ψ '' T)) = ∫_{ψ '' T} Jac dvol_h`. -/
theorem riemannianVolumeMeasure_image_eq_setLIntegral_jacobian (e : E ≃L[ℝ] E')
    (he : Measure.map e (modelHaar (E := E)) = modelHaar (E := E'))
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {ψ : E' → N}
    {φ : N → M} {U : Set E} {U' T : Set E'} (hU : IsOpen U) (hU' : IsOpen U')
    (hT : MeasurableSet T) (hTU : e ⁻¹' T ⊆ U) (hTU' : T ⊆ U')
    (hf : ContMDiffOn 𝓘(ℝ, E) I 1 (φ ∘ ψ ∘ e) U) (hψ : ContMDiffOn 𝓘(ℝ, E') J 1 ψ U')
    (hfi : InjOn (φ ∘ ψ ∘ e) (e ⁻¹' T)) (hψi : InjOn ψ T)
    (hpos : ∀ z ∈ T, 0 < paramDensity (I := J) h ψ z) {Jac : N → ℝ}
    (hJm : AEMeasurable Jac ((riemannianVolumeMeasure J N h).restrict (ψ '' T)))
    (hJ : ∀ z ∈ e ⁻¹' T, Jac (ψ (e z)) =
      paramDensity (I := I) g (φ ∘ ψ ∘ e) z / paramDensity (I := J) h ψ (e z)) :
    riemannianVolumeMeasure I M g (φ '' (ψ '' T)) =
      ∫⁻ x in ψ '' T, ENNReal.ofReal (Jac x) ∂riemannianVolumeMeasure J N h := by
  have himg : φ '' (ψ '' T) = (φ ∘ ψ ∘ e) '' (e ⁻¹' T) := by
    rw [image_comp, image_comp, Set.image_preimage_eq T e.surjective]
  rw [himg, ← setLIntegral_one,
    setLIntegral_image_eq_of_paramDensity e he g h hU hU' hT hTU hTU' hf hψ hfi hψi
      (fun _ => 1) aemeasurable_const (fun x => ENNReal.ofReal (Jac x)) hJm.ennreal_ofReal]
  intro z hz
  rw [hJ z hz, mul_one, ← ENNReal.ofReal_mul (hpos _ hz).le, mul_div_cancel₀ _
    (hpos _ hz).ne']

end RicciFlow.Analysis.Manifold.ParamDensityTransfer
