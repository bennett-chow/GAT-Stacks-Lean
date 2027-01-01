/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJOriginalProof
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJNativeStatement
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalCovectorJConsumersProof

/-! Genuine physical minimal Hodge consumers. The older compact tensor models are
reused immutably; all codifferential and Hodge-energy assertions here are new proofs. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJConsumers
open CanonicalMinimalHodgeJ CanonicalMinimalHodgeJProof
open DifferentialGeometry.Geometry.Operator
open private covector_zero_iff from RicciFlow.Analysis.Complex.CanonicalMinimalHodgeJ
open private plane_real_inner from RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Canonical J on the first real unit vector of the actual complex-plane model. -/
theorem modelJ_one (z : ℂ) :
    ComplexManifold.canonicalRealTangentJ z (1 : ℂ) = (Complex.I : ℂ) := by
  exact (CanonicalKahler.canonicalJ_model z (1 : ℂ)).trans (by
    change Complex.I * 1 = Complex.I
    exact mul_one _)
/-- Canonical J on the second real unit vector of the same model. -/
theorem modelJ_I (z : ℂ) :
    ComplexManifold.canonicalRealTangentJ z Complex.I = (-1 : ℂ) := by
  exact (CanonicalKahler.canonicalJ_model z Complex.I).trans (by
    change Complex.I * Complex.I = -1
    exact Complex.I_mul_I)

/-- The inhabited zero-dimensional graph is killed by its injective physical realization. -/
theorem zeroDimensionConsumer : CanonicalMinimalHodgeJOriginal.ZeroDimensionConsumer := by
  obtain ⟨hne, hg, _, hzero, _, hq⟩ := CanonicalCovectorJConsumers.zeroDimensionConsumer
  refine ⟨hne, hg, nativeContract _ hg, conditionalRealization _ hg, ?_, hzero, hq⟩
  intro B hB u
  apply hB.2.2.1.2.2.1
  exact (hzero (realize B u)).trans (hzero (realize B 0)).symm

/-- Empty uses the original positive-dimensional model and actual physical quotient. -/
theorem emptyConsumer : CanonicalMinimalHodgeJOriginal.EmptyConsumer := by
  let : TopologicalSpace Empty := ⊥
  let : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  let : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  obtain ⟨he, _, g, hg, hzero, _, hq⟩ := CanonicalCovectorJConsumers.emptyConsumer
  refine ⟨he, g, hg, nativeContract g hg, conditionalRealization g hg, ?_, hzero, hq⟩
  intro B hB u
  apply hB.2.2.1.2.2.1
  exact (hzero (realize B u)).trans (hzero (realize B 0)).symm

/-- Near the origin, the actual Euclidean covariant derivative is the nonzero Hessian. -/
theorem flat_nabla_of_near (α : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1)
    (hnear : ∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α z = z.re • Complex.reCLM)
    (v w : ℂ) :
    (cotangentCov (LeviCivita (euclideanMetric (E := ℂ)))).toFun (asCovector α) 0 v w =
      v.re * w.re := by
  let g := euclideanMetric (E := ℂ)
  let a0 : CanonicalCovectorJOriginal.Section (E := ℂ) (M := ℂ) :=
    fun z => z.re • Complex.reCLM
  have h0 : CanonicalCovectorJOriginal.Smooth a0 := Complex.reCLM.contMDiff.smul_section
    (CanonicalCovectorJConsumers.smooth_const_covector Complex.reCLM)
  have hnabla (v : ℂ) : CanonicalCovectorJOriginal.nabla g a0 0 v =
      v.re • Complex.reCLM := by
    let X : ℂ → ℂ := fun z => z.re • (1 : ℂ)
    have hX : ContDiff ℝ ∞ X := Complex.reCLM.contDiff.smul contDiff_const
    have hflat : a0 = metricFlat g X := by
      funext z
      ext w
      let q : ℂ := w
      change z.re * q.re = inner ℝ (z.re • (1 : ℂ)) q
      simp only [real_inner_smul_left, plane_real_inner, Complex.one_re, Complex.one_im,
        one_mul, zero_mul, add_zero]
    rw [hflat]
    ext w
    change (cotangentCov (LeviCivita g)).toFun (metricFlat g X) 0 v w = v.re * w.re
    erw [cotangentCov_metricDuality g
      ((contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hX.contDiffAt)).mdifferentiableAt (by simp)),
      CurvedMapEnergy.leviCivita_euclidean (hX.differentiable (by simp) 0)]
    have hder : fderiv ℝ X 0 = Complex.reCLM.smulRight (1 : ℂ) := by
      exact (Complex.reCLM.hasFDerivAt.smul_const (1 : ℂ)).fderiv
    rw [hder]
    let q : ℂ := w
    change inner ℝ (v.re • (1 : ℂ)) q = v.re * q.re
    simp only [real_inner_smul_left, plane_real_inner, Complex.one_re, Complex.one_im,
      one_mul, zero_mul, add_zero]
  have hloc : ∀ᶠ z in 𝓝 (0 : ℂ), asCovector α z = a0 z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    exact hnear z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hcov := (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((asCovector_contMDiff α 0).mdifferentiableAt (by simp))
    ((h0 0).mdifferentiableAt (by simp)) Filter.univ_mem hloc
  rw [hcov]
  exact congrArg (fun a : ℂ →L[ℝ] ℝ => a w) (hnabla v)

/-- The delta and exterior derivative are computed from the actual local Hessian. -/
theorem flat_derivative_values (α : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1)
    (hnear : ∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α z = z.re • Complex.reCLM) :
    deltaOne (euclideanMetric (E := ℂ)) α 0 = -1 ∧
      derivativePair (euclideanMetric (E := ℂ)) α α 0 = 1 := by
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by simp⟩
  let g := euclideanMetric (E := ℂ)
  have hn := flat_nabla_of_near α hnear
  have hs : ∑ i : Fin (Module.finrank ℝ ℂ),
      (show ℂ from smoothOrthoFrame g 0 i 0).re *
        (show ℂ from smoothOrthoFrame g 0 i 0).re = 1 := by
    have hp := g_inner_eq_orthonormal_parseval_sum g (0 : ℂ) (1 : ℂ) (1 : ℂ)
      (fun i => smoothOrthoFrame g 0 i 0) (smoothOrthoFrame_orthonormal_at_center g 0)
    change inner ℝ (1 : ℂ) 1 = ∑ i, inner ℝ (1 : ℂ) (show ℂ from smoothOrthoFrame g 0 i 0) *
      inner ℝ (show ℂ from smoothOrthoFrame g 0 i 0) (1 : ℂ) at hp
    calc
      _ = ∑ i, inner ℝ (1 : ℂ) (show ℂ from smoothOrthoFrame g 0 i 0) *
          inner ℝ (show ℂ from smoothOrthoFrame g 0 i 0) (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        let e : ℂ := smoothOrthoFrame g 0 i 0
        change e.re * e.re = inner ℝ (1 : ℂ) e * inner ℝ e (1 : ℂ)
        simp only [plane_real_inner, Complex.one_re, Complex.one_im, one_mul, mul_one,
          zero_mul, mul_zero, add_zero]
      _ = inner ℝ (1 : ℂ) 1 := hp.symm
      _ = 1 := by norm_num
  have hd : deltaOne g α 0 = -1 := by
    unfold deltaOne
    apply congrArg Neg.neg
    exact (Finset.sum_congr rfl (fun i _ => hn _ _)).trans hs
  have htwo (v w : ℂ) : DifferentialForm.exteriorDerivative α 0 ![v, w] = 0 := by
    erw [exteriorDerivative_apply_eq_cotangentCov_sub g α 0 v w, hn, hn]
    ring
  have hpair : twoFormPair g 0 (DifferentialForm.exteriorDerivative α)
      (DifferentialForm.exteriorDerivative α) = 0 := by
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact mul_eq_zero_of_left (htwo _ _) _
  refine ⟨hd, ?_⟩
  change twoFormPair g 0 (DifferentialForm.exteriorDerivative α)
    (DifferentialForm.exteriorDerivative α) + deltaOne g α 0 * deltaOne g α 0 = 1
  rw [hpair, hd]
  norm_num

section PositiveEnergy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [local instance] CanonicalMinimalHodgeJ.realManifoldInstance
/-- Positive actual derivative density at one point produces positive physical core energy. -/
theorem coreEnergy_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : compactForms (I := 𝓘(ℝ, E)) (M := M) 1) (x : M)
    (hx : 0 < derivativePair g α.val α.val x) : 0 < coreEnergy g α.val α.val := by
  let : (riemannianVolumeMeasure 𝓘(ℝ, E) M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have hd : Continuous (deltaOne g α.val) := by
    obtain ⟨f, hf, _⟩ := deltaOne_smooth_realization g α.val
    exact (funext hf) ▸ f.contMDiff.continuous
  apply integral_pos_of_integrable_nonneg_nonzero (x := x)
  · exact (twoFormPair_self_continuous g (DifferentialForm.exteriorDerivative α.val)).add
      (hd.mul hd)
  · exact ((physicalMinimalHodgeForm g).1.2 α α).1
  · intro y
    exact add_nonneg (twoFormPair_self_nonneg g (DifferentialForm.exteriorDerivative α.val) y)
      (mul_self_nonneg _)
  · exact hx.ne'
/-- Core energy of an actual energy-preserving graph action is the physical integral. -/
theorem action_energy_core (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : CoreMaps g)
    (hF : ClosedFormContract B) (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (he : ∀ u v, Minimal.energy B (H u) (H v) = Minimal.energy B u v)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) :
    Minimal.energy B (H (coreInclusion B α)) (H (coreInclusion B α)) =
      coreEnergy g α.val α.val := by
  calc
    _ = Minimal.energy B (coreInclusion B α) (coreInclusion B α) := he _ _
    _ = coreEnergy g α.val α.val := hF.2.2.2.2.2.2.2.2.2.2.1 α α
end PositiveEnergy

/-- A fixed actual compact core model is available for every physical core dictionary. -/
theorem flatCore (B : CoreMaps (euclideanMetric (E := ℂ))) (hB : CoreMapIdentities B) :
    ∃ α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ),
      (∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = z.re • Complex.reCLM) ∧
      closure {z : ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      deltaOne (euclideanMetric (E := ℂ)) α.val 0 = -1 ∧
      derivativePair (euclideanMetric (E := ℂ)) α.val α.val 0 = 1 ∧
      0 < coreEnergy (euclideanMetric (E := ℂ)) α.val α.val := by
  let g := euclideanMetric (E := ℂ)
  obtain ⟨_, S, hnear, hsup, _, _, _⟩ := CanonicalCovectorJConsumers.flatCompactConsumer
  let α := (coreEquiv g B hB).symm S
  have hone : B.one α = S := (coreEquiv g B hB).apply_symm_apply S
  have hsection (z : ℂ) : asCovector α.val z = CanonicalCovectorJOriginal.coreSection g S z := by
    rw [← coreSection_one g B hB, hone]
  have hα (z : ℂ) (hz : ‖z‖ < (1 / 2 : ℝ)) :
      asCovector α.val z = z.re • Complex.reCLM := (hsection z).trans (hnear z hz)
  have hsupport : closure {z : ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ) 1 := by
    have he : closure {z : ℂ | α.val z ≠ 0} = CanonicalCovectorJOriginal.sectionSupport
        (CanonicalCovectorJOriginal.coreSection g S) := by
      congr 1
      ext z
      change α.val z ≠ 0 ↔ CanonicalCovectorJOriginal.coreSection g S z ≠ 0
      exact (not_congr (covector_zero_iff α.val z).symm).trans
        (by rw [hsection])
    rw [he, CanonicalCovectorJ.tensorCovector_support]
    exact hsup
  obtain ⟨hd, hp⟩ := flat_derivative_values α.val hα
  have henergy : 0 < coreEnergy g α.val α.val := coreEnergy_pos g α 0 (by rw [hp]; norm_num)
  exact ⟨α, hα, hsupport, hd, hp, henergy⟩

/-- The nonconstant compact plane form has positive physical Hodge energy and exact delta. -/
theorem flatCompactConsumer : CanonicalMinimalHodgeJOriginal.FlatCompactConsumer := by
  let g := euclideanMetric (E := ℂ)
  have hg : CanonicalCovectorJOriginal.IsKahler g :=
    CanonicalKahlerPotential.euclideanPlane_isKahler
  obtain ⟨B, C, H, hData, hAction⟩ := (nativeContract g hg).2
  obtain ⟨α, hα, hsupport, hd, hp, henergy⟩ := flatCore B hData.1
  refine ⟨hg, B, C, H, α, hData, hAction, hα, hsupport, hd, hp, henergy, ?_, ?_, ?_⟩
  · rw [hAction.1.1, hα (1 / 4 : ℂ) (by norm_num)]
    change ((1 / 4 : ℂ).re) *
      (show ℂ from ComplexManifold.canonicalRealTangentJ (1 / 4 : ℂ) Complex.I).re = -(1 / 4)
    rw [modelJ_I]
    norm_num
  · exact action_energy_core g B hData.2.2.1 H
      hAction.2.1.2.2.2.2.1 α
  · exact (hAction.1.2.2.2.2.2.1 α).symm


private theorem connection_metric_transport
    (I J : ModelWithCorners ℝ (ℂ × ℂ) (ℂ × ℂ))
    (C D : ChartedSpace (ℂ × ℂ) (ℂ × ℂ)) (hI : I = J) (hC : C = D)
    (sI : letI := C; IsManifold I ∞ (ℂ × ℂ))
    (sJ : letI := D; IsManifold J ∞ (ℂ × ℂ))
    (bJ : letI := D; BoundarylessManifold J (ℂ × ℂ))
    (g : letI := C; letI := sI; SmoothRiemannianMetric I (ℂ × ℂ))
    (h : letI := D; letI := sJ; SmoothRiemannianMetric J (ℂ × ℂ))
    (hi : ∀ (x v w : ℂ × ℂ),
      (letI := C; letI := sI; g.inner x v w) =
      (letI := D; letI := sJ; h.inner x v w)) (x a b : ℂ × ℂ) :
    (letI := C; letI := sI;
      (show ℂ × ℂ from (LeviCivita g).toFun (fun _ => b) x a)) =
    (letI := D; letI := sJ; letI := bJ;
      (show ℂ × ℂ from (LeviCivita h).toFun (fun _ => b) x a)) := by
  subst J
  subst D
  let := C
  let := sI
  have he : g = h := SmoothRiemannianMetric.ext_inner hi
  subst h
  rfl

/-- The actual product connection on constant fields vanishes at the round center. -/
theorem roundFlat_connection_zero (v w : ℂ × ℂ) :
    (LeviCivita (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
      (euclideanMetric (E := ℂ)))).toFun (fun _ => w) (0 : ℂ × ℂ) v = 0 := by
  let g := CurvedMapEnergy.roundMetric
  let h := euclideanMetric (E := ℂ)
  have he := connection_metric_transport 𝓘(ℝ, ℂ × ℂ)
    (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (chartedSpaceSelf (ℂ × ℂ)) (prodChartedSpace ℂ ℂ ℂ ℂ)
    modelWithCornersSelf_prod chartedSpaceSelf_prod.symm
    (by infer_instance)
    (IsManifold.prod (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) ℂ ℂ)
    (ModelWithCorners.BoundarylessManifold.prod (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)))
    (CanonicalKahler.modelProductMetric g h) (g.prod h) (fun _ _ _ => rfl) 0 v w
  apply he.trans
  let Y : ContMDiffSection 𝓘(ℝ, ℂ) ℂ ∞ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type) :=
    ⟨fun _ => w.1, by
      intro x
      exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const⟩
  let Z : ContMDiffSection 𝓘(ℝ, ℂ) ℂ ∞ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type) :=
    ⟨fun _ => w.2, by
      intro x
      exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const⟩
  have hp := leviCivita_productVectorField_apply g h Y Z (0 : ℂ × ℂ) v
  change (LeviCivita (g.prod h)).toFun (fun _ => w) (0 : ℂ × ℂ) v = _ at hp
  rw [hp]
  apply Prod.ext
  · change (LeviCivita CurvedMapEnergy.roundMetric).toFun (fun _ => w.1) 0 v.1 = 0
    erw [CurvedMapEnergy.leviCivita_plane _ _ _ (differentiableAt_const w.1),
      CurvedMapEnergy.roundConnectionCoefficient]
    simp
    rfl
  · change (LeviCivita (euclideanMetric (E := ℂ))).toFun (fun _ => w.2) 0 v.2 = 0
    erw [CurvedMapEnergy.leviCivita_euclidean (differentiableAt_const w.2), fderiv_const]
    rfl

/-- The first real coordinate in the unchanged product model. -/
def firstRe : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
/-- The second real coordinate in the unchanged product model. -/
def secondRe : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
/-- The genuine nonconstant mixed covector used by the original consumer. -/
def roundFlatSection (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (1 + firstRe z) • firstRe + secondRe

/-- Smoothness is in the actual cotangent bundle topology. -/
theorem roundFlatSection_smooth : CanonicalCovectorJOriginal.Smooth roundFlatSection :=
  ((contMDiff_const.add firstRe.contMDiff).smul_section
    (CanonicalCovectorJConsumers.smooth_const_covector firstRe)).add_section
      (CanonicalCovectorJConsumers.smooth_const_covector secondRe)

/-- The actual curved covector Hessian at zero retains its nonconstant first component. -/
theorem roundFlat_nabla (v w : ℂ × ℂ) :
    (cotangentCov (LeviCivita (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
      (euclideanMetric (E := ℂ))))).toFun roundFlatSection 0 v w = v.1.re * w.1.re := by
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  let Y : (z : ℂ × ℂ) → TangentSpace 𝓘(ℝ, ℂ × ℂ) z := fun _ => w
  have hY : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).tangent)
      (T% Y) (0 : ℂ × ℂ) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      (show ContDiffAt ℝ ∞ (fun _ : ℂ × ℂ => w) 0 from contDiffAt_const)).mdifferentiableAt
        (by simp)
  have h := cotangentCov_dualPairing (LeviCivita g)
    ((roundFlatSection_smooth 0).mdifferentiableAt (by simp)) hY v
  erw [roundFlat_connection_zero, map_zero, add_zero] at h
  have hd : fderiv ℝ (fun z : ℂ × ℂ => roundFlatSection z w) 0 =
      w.1.re • firstRe := by
    have hf := (((firstRe.hasFDerivAt (x := (0 : ℂ × ℂ))).const_add (1 : ℝ)).mul_const
      (firstRe w)).add_const (secondRe w)
    exact hf.fderiv
  have hm : mvfderiv 𝓘(ℝ, ℂ × ℂ) (fun z => roundFlatSection z w) 0 v =
      v.1.re * w.1.re := by
    change (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fun z => roundFlatSection z w) 0) v = _
    erw [mfderiv_eq_fderiv, hd]
    change w.1.re * v.1.re = v.1.re * w.1.re
    ring
  exact h.symm.trans hm

/-- The actual localized form retains the curved center Hessian. -/
theorem roundFlat_nabla_of_near (α : DifferentialForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) 1)
    (hnear : ∀ z : ℂ × ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α z = roundFlatSection z)
    (v w : ℂ × ℂ) :
    (cotangentCov (LeviCivita (CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
      (euclideanMetric (E := ℂ))))).toFun (asCovector α) 0 v w = v.1.re * w.1.re := by
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  have hloc : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), asCovector α z = roundFlatSection z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    exact hnear z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hcov := (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((asCovector_contMDiff α 0).mdifferentiableAt (by simp))
    ((roundFlatSection_smooth 0).mdifferentiableAt (by simp)) Filter.univ_mem hloc
  rw [hcov]
  exact roundFlat_nabla v w

/-- Curved inverse-metric contraction gives the required quarter and sixteenth. -/
theorem roundFlat_derivative_values (α : DifferentialForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) 1)
    (hnear : ∀ z : ℂ × ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α z = roundFlatSection z) :
    let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
      (euclideanMetric (E := ℂ))
    deltaOne g α 0 = -(1 / 4 : ℝ) ∧ derivativePair g α α 0 = 1 / 16 := by
  let : NeZero (Module.finrank ℝ (ℂ × ℂ)) := ⟨by simp⟩
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  have hn := roundFlat_nabla_of_near α hnear
  have hinner (v : ℂ × ℂ) : g.inner 0 ((1 / 4 : ℂ), (0 : ℂ)) v = v.1.re := by
    erw [CanonicalKahler.modelProductMetric_inner, CurvedMapEnergy.roundMetric_inner]
    change 4 / (1 + Complex.normSq (0 : ℂ)) ^ 2 * inner ℝ (1 / 4 : ℂ) v.1 +
      inner ℝ (0 : ℂ) v.2 = _
    norm_num [plane_real_inner]
    ring
  have hs : ∑ i : Fin (Module.finrank ℝ (ℂ × ℂ)),
      (show ℂ × ℂ from smoothOrthoFrame g 0 i 0).1.re *
        (show ℂ × ℂ from smoothOrthoFrame g 0 i 0).1.re = 1 / 4 := by
    have hp := g_inner_eq_orthonormal_parseval_sum g (0 : ℂ × ℂ)
      ((1 / 4 : ℂ), (0 : ℂ)) ((1 / 4 : ℂ), (0 : ℂ))
      (fun i => smoothOrthoFrame g 0 i 0) (smoothOrthoFrame_orthonormal_at_center g 0)
    have he (i : Fin (Module.finrank ℝ (ℂ × ℂ))) :
        g.inner 0 ((1 / 4 : ℂ), (0 : ℂ)) (smoothOrthoFrame g 0 i 0) *
          g.inner 0 (smoothOrthoFrame g 0 i 0) ((1 / 4 : ℂ), (0 : ℂ)) =
        (show ℂ × ℂ from smoothOrthoFrame g 0 i 0).1.re ^ 2 := by
      rw [g.symm 0 (smoothOrthoFrame g 0 i 0) ((1 / 4 : ℂ), (0 : ℂ))]
      erw [hinner]
      ring
    rw [hinner] at hp
    calc
      _ = ∑ i, g.inner 0 ((1 / 4 : ℂ), (0 : ℂ)) (smoothOrthoFrame g 0 i 0) *
          g.inner 0 (smoothOrthoFrame g 0 i 0) ((1 / 4 : ℂ), (0 : ℂ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he]
        ring
      _ = (show ℂ from (1 / 4 : ℂ)).re := hp.symm
      _ = 1 / 4 := by norm_num
  have hd : deltaOne g α 0 = -(1 / 4 : ℝ) := by
    unfold deltaOne
    apply congrArg Neg.neg
    exact (Finset.sum_congr rfl (fun i _ => hn _ _)).trans hs
  have htwo (v w : ℂ × ℂ) : DifferentialForm.exteriorDerivative α 0 ![v, w] = 0 := by
    erw [exteriorDerivative_apply_eq_cotangentCov_sub g α 0 v w, hn, hn]
    ring
  have hpair : twoFormPair g 0 (DifferentialForm.exteriorDerivative α)
      (DifferentialForm.exteriorDerivative α) = 0 := by
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact mul_eq_zero_of_left (htwo _ _) _
  refine ⟨hd, ?_⟩
  change twoFormPair g 0 (DifferentialForm.exteriorDerivative α)
    (DifferentialForm.exteriorDerivative α) + deltaOne g α 0 * deltaOne g α 0 = 1 / 16
  rw [hpair, hd]
  norm_num


/-- Coordinate evaluation of an arbitrary real covector on the original complex plane. -/
theorem plane_covector_apply (a : ℂ →L[ℝ] ℝ) (z : ℂ) :
    a z = z.re * a 1 + z.im * a Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  exact (congrArg a hz).trans (by rw [map_add, map_smul, map_smul]; rfl)

/-- The actual inverse Euclidean metric is the sum over the real orthonormal frame. -/
theorem plane_covector_pair (z : ℂ) (a : ℂ →L[ℝ] ℝ) :
    covectorPair (euclideanMetric (E := ℂ)) z a a = a 1 ^ 2 + a Complex.I ^ 2 := by
  let g := euclideanMetric (E := ℂ)
  let w : ℂ := ⟨a 1, a Complex.I⟩
  have ha : a = g.inner z w := by
    ext v
    change a v = inner ℝ w v
    rw [plane_covector_apply, plane_real_inner]
    change v.re * a 1 + v.im * a Complex.I = a 1 * v.re + a Complex.I * v.im
    ring
  calc
    _ = covectorPair g z (g.inner z w) (g.inner z w) :=
      congrArg₂ (covectorPair g z) ha ha
    _ = g.inner z w w := CanonicalCovectorJConsumers.pair_flat g z w w
    _ = a 1 ^ 2 + a Complex.I ^ 2 := by
      change inner ℝ w w = _
      rw [plane_real_inner]
      change a 1 * a 1 + a Complex.I * a Complex.I = _
      ring

/-- The original complex-valued covector obeys the canonical multiplication-by-i law. -/
theorem complexCovector_J (α : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1) (z : ℂ) :
    (CanonicalMinimalHodgeJOriginal.complexCovector α z).comp
      (ComplexManifold.canonicalRealTangentJ z) =
        Complex.I • CanonicalMinimalHodgeJOriginal.complexCovector α z := by
  ext v
  change ((asCovector α z (ComplexManifold.canonicalRealTangentJ z v) : ℝ) : ℂ) -
    Complex.I * ((asCovector α z (ComplexManifold.canonicalRealTangentJ z
      (ComplexManifold.canonicalRealTangentJ z v)) : ℝ) : ℂ) =
      Complex.I * (((asCovector α z v : ℝ) : ℂ) -
        Complex.I * ((asCovector α z (ComplexManifold.canonicalRealTangentJ z v) : ℝ) : ℂ))
  rw [ComplexManifold.canonicalRealTangentJ_sq, map_neg, Complex.ofReal_neg]
  simp only [mul_sub, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul, sub_neg_eq_add,
    mul_neg]
  ring

/-- The two real frame directions give exactly twice the physical real covector mass. -/
theorem complexCovector_density (α : DifferentialForm 𝓘(ℝ, ℂ) ℂ 1) (z : ℂ) :
    CanonicalMinimalHodgeJOriginal.complexCovectorPlaneDensity α z =
      2 * covectorPair (euclideanMetric (E := ℂ)) z (asCovector α z) (asCovector α z) := by
  have h1 : CanonicalMinimalHodgeJOriginal.complexCovector α z (1 : ℂ) =
      (asCovector α z (1 : ℂ) : ℂ) - Complex.I * (asCovector α z Complex.I : ℂ) := by
    change (asCovector α z (1 : ℂ) : ℂ) - Complex.I *
      (asCovector α z (ComplexManifold.canonicalRealTangentJ z (1 : ℂ)) : ℂ) = _
    rw [modelJ_one]
  have hi : CanonicalMinimalHodgeJOriginal.complexCovector α z Complex.I =
      (asCovector α z Complex.I : ℂ) + Complex.I * (asCovector α z (1 : ℂ) : ℂ) := by
    change (asCovector α z Complex.I : ℂ) - Complex.I *
      (asCovector α z (ComplexManifold.canonicalRealTangentJ z Complex.I) : ℂ) = _
    rw [modelJ_I]
    erw [map_neg, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
  unfold CanonicalMinimalHodgeJOriginal.complexCovectorPlaneDensity
  rw [h1, hi]
  erw [plane_covector_pair]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  ring_nf
  rfl

/-- Actual compact mass integrability and the inherited physical L2 norm. -/
theorem complexCovector_mass (B : CoreMaps (euclideanMetric (E := ℂ)))
    (hB : CoreMapIdentities B) (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) :
    Integrable (CanonicalMinimalHodgeJOriginal.complexCovectorPlaneDensity α.val)
      (riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (euclideanMetric (E := ℂ))) ∧
    (∫ z, CanonicalMinimalHodgeJOriginal.complexCovectorPlaneDensity α.val z
      ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (euclideanMetric (E := ℂ))) =
        2 * ‖oneL2 B α‖ ^ 2 := by
  let g := euclideanMetric (E := ℂ)
  have hp := CanonicalCovectorJ.integrable_core_pair g (B.one α) (B.one α)
  have hi : Integrable (fun z => covectorPair g z (asCovector α.val z) (asCovector α.val z))
      (riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g) := by
    simpa only [coreSection_one g B hB, CanonicalCovectorJOriginal.pair,
      CanonicalCovectorJOriginal.volume, covectorPair] using hp
  have hd := funext (complexCovector_density α.val)
  refine ⟨hd ▸ hi.const_mul 2, ?_⟩
  rw [hd, integral_const_mul]
  have hm := hB.2.2.2.2.2.2.2.1 α α
  rw [real_inner_self_eq_norm_sq] at hm
  exact congrArg (fun x : ℝ => 2 * x) hm.symm

/-- The genuine flat complex covector has nonzero Hermitian energy with the exact factor two. -/
theorem complexScalarConsumer : CanonicalMinimalHodgeJOriginal.ComplexScalarConsumer := by
  let g := euclideanMetric (E := ℂ)
  obtain ⟨hg, B, C, H, α, hData, hAction, hα, hsup, _, _, henergy, _, _, _⟩ := flatCompactConsumer
  obtain ⟨hi, hm⟩ := complexCovector_mass B hData.1 α
  refine ⟨hg, B, C, H, α, hData, hAction, hα, hsup, henergy,
    complexCovector_J α.val, ?_, ?_, ?_, complexCovector_density α.val, hi, hm, ?_⟩
  · intro z
    have he : CanonicalMinimalHodgeJOriginal.complexCovector (C α).val z =
        (CanonicalMinimalHodgeJOriginal.complexCovector α.val z).comp
          (ComplexManifold.canonicalRealTangentJ z) := by
      ext v
      change (asCovector (C α).val z v : ℂ) - Complex.I *
          (asCovector (C α).val z (ComplexManifold.canonicalRealTangentJ z v) : ℂ) = _
      rw [hAction.1.1]
      rfl
    exact he.trans (complexCovector_J α.val z)
  · change (asCovector α.val (1 / 4 : ℂ) (1 : ℂ) : ℂ) - Complex.I *
        (asCovector α.val (1 / 4 : ℂ)
          (ComplexManifold.canonicalRealTangentJ (1 / 4 : ℂ) (1 : ℂ)) : ℂ) = _
    rw [hα _ (by norm_num)]
    change ((((1 / 4 : ℂ).re) * (1 : ℂ).re : ℝ) : ℂ) - Complex.I *
      ((((1 / 4 : ℂ).re) * (show ℂ from
        ComplexManifold.canonicalRealTangentJ (1 / 4 : ℂ) (1 : ℂ)).re : ℝ) : ℂ) = _
    rw [modelJ_one]
    norm_num
  · change (asCovector α.val (1 / 4 : ℂ) Complex.I : ℂ) - Complex.I *
      (asCovector α.val (1 / 4 : ℂ)
        (ComplexManifold.canonicalRealTangentJ (1 / 4 : ℂ) Complex.I) : ℂ) = _
    rw [hα _ (by norm_num)]
    change ((((1 / 4 : ℂ).re) * Complex.I.re : ℝ) : ℂ) - Complex.I *
      ((((1 / 4 : ℂ).re) * (show ℂ from
        ComplexManifold.canonicalRealTangentJ (1 / 4 : ℂ) Complex.I).re : ℝ) : ℂ) = _
    rw [modelJ_I]
    norm_num
    ring
  · rcases hAction.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hd, _, hr⟩
    rw [hr, hd]
    have he := hData.2.2.1.2.2.2.2.2.2.2.2.2.2.1 α α
    exact congrArg (fun x : ℝ => Complex.I * (x : ℂ)) he


/-- Compactly localize a smooth covector in the actual model and original tensor dictionary. -/
theorem localizedCore {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (g : SmoothRiemannianMetric 𝓘(ℝ, V) V)
    (B : CoreMaps g) (hB : CoreMapIdentities B)
    (a : CanonicalCovectorJOriginal.Section (E := V) (M := V))
    (ha : CanonicalCovectorJOriginal.Smooth a) :
    ∃ α : CanonicalMinimalHodgeJOriginal.Core (E := V) (M := V),
      (∀ z, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = a z) ∧
      closure {z : V | α.val z ≠ 0} ⊆ Metric.closedBall (0 : V) 1 := by
  let β := CanonicalCovectorJConsumers.unitBump (V := V)
  let s : CanonicalCovectorJOriginal.Section (E := V) (M := V) := fun z => β z • a z
  have hs : CanonicalCovectorJOriginal.Smooth s := β.contDiff.contMDiff.smul_section ha
  have hsup := CanonicalCovectorJConsumers.localized_support a
  let S := CanonicalCovectorJ.compactCovectorTensor g s hs
    ((isCompact_closedBall (0 : V) 1).of_isClosed_subset isClosed_closure hsup)
  let α := (coreEquiv g B hB).symm S
  have hsec (z : V) : asCovector α.val z = s z := by
    rw [← coreSection_one g B hB]
    change CanonicalCovectorJOriginal.coreSection g ((coreEquiv g B hB) α) z = _
    rw [LinearEquiv.apply_symm_apply]
    exact congrFun (CanonicalCovectorJ.coreSection_compactCovectorTensor g s hs _) z
  refine ⟨α, ?_, ?_⟩
  · intro z hz
    rw [hsec]
    change β z • a z = a z
    rw [β.one_of_mem_closedBall, one_smul]
    simpa only [Metric.mem_closedBall, dist_zero_right, β,
      CanonicalCovectorJConsumers.unitBump] using hz.le
  · have he : closure {z : V | α.val z ≠ 0} = CanonicalCovectorJOriginal.sectionSupport s := by
      congr 1
      ext z
      change α.val z ≠ 0 ↔ s z ≠ 0
      exact (not_congr (covector_zero_iff α.val z).symm).trans (by rw [hsec])
    exact he ▸ hsup

/-- The genuine curved compact model has the original physical mixed mass and new Hodge energy. -/
theorem curvedProductConsumer : CanonicalMinimalHodgeJOriginal.CurvedProductConsumer := by
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  obtain ⟨hg, _, _, hmass, hricci, hrot, hnonscalar, _⟩ :=
    CanonicalCovectorJConsumers.curvedProductConsumer
  obtain ⟨B, C, H, hData, hAction⟩ := (nativeContract g hg).2
  obtain ⟨α, hα, hsup⟩ := localizedCore g B hData.1 roundFlatSection roundFlatSection_smooth
  obtain ⟨hd, hp⟩ := roundFlat_derivative_values α.val hα
  have henergy : 0 < coreEnergy g α.val α.val := coreEnergy_pos g α 0 (by rw [hp]; norm_num)
  refine ⟨hg, B, C, H, α, hData, hAction, hα, hsup, hmass, hricci, hnonscalar,
    hd, hp, henergy, ?_, action_energy_core g B hData.2.2.1 H hAction.2.1.2.2.2.2.1 α⟩
  have hzero : asCovector α.val (0 : ℂ × ℂ) = firstRe + secondRe := by
    rw [hα 0 (by norm_num)]
    change (1 + (0 : ℂ).re) • firstRe + secondRe = _
    norm_num
  rw [hAction.1.1, hzero]
  exact hrot

/-- A scalar derivative has compact native form support inside the original scalar support. -/
theorem compact_dFunction (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
    (hf : HasCompactSupport (f : ℂ → ℝ)) :
    dFunction f ∈ compactForms (I := 𝓘(ℝ, ℂ)) (M := ℂ) 1 := by
  change IsCompact (closure {z : ℂ | dFunction f z ≠ 0})
  apply hf.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra hzf
  apply hz
  apply (covector_zero_iff (dFunction f) z).mp
  ext v
  rw [asCovector_dFunction]
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f z) v = _
  erw [mfderiv_eq_fderiv, fderiv_of_notMem_tsupport ℝ hzf]
  rfl

/-- A fixed compact scalar equals the genuine nonzero-Hessian potential near zero. -/
def compactQuadratic : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ :=
  ⟨fun z => (CanonicalCovectorJConsumers.unitBump (V := ℂ)) z *
    CanonicalKahlerPotential.quadraticPotential z,
    (CanonicalCovectorJConsumers.unitBump (V := ℂ)).contDiff.contMDiff.mul
      CanonicalKahlerPotential.quadraticPotential.contMDiff⟩

/-- Its actual support is contained in the closed unit ball. -/
theorem compactQuadratic_support : tsupport (compactQuadratic : ℂ → ℝ) ⊆
    Metric.closedBall (0 : ℂ) 1 := by
  have h : tsupport (compactQuadratic : ℂ → ℝ) ⊆
      tsupport (CanonicalCovectorJConsumers.unitBump (V := ℂ)) := by
    apply closure_mono
    intro z hz hzero
    apply hz
    change (CanonicalCovectorJConsumers.unitBump (V := ℂ)) z *
      CanonicalKahlerPotential.quadraticPotential z = 0
    rw [hzero, zero_mul]
  simpa only [ContDiffBump.tsupport_eq, CanonicalCovectorJConsumers.unitBump] using h

/-- Local equality is on an open neighborhood, not only at one point. -/
theorem compactQuadratic_near (z : ℂ) (hz : ‖z‖ < (1 / 2 : ℝ)) :
    compactQuadratic z = CanonicalKahlerPotential.quadraticPotential z := by
  change (CanonicalCovectorJConsumers.unitBump (V := ℂ)) z * _ = _
  rw [(CanonicalCovectorJConsumers.unitBump (V := ℂ)).one_of_mem_closedBall, one_mul]
  simpa only [Metric.mem_closedBall, dist_zero_right,
    CanonicalCovectorJConsumers.unitBump] using hz.le

/-- Germ equality supplies all required actual scalar derivatives. -/
theorem compactQuadratic_germ (z : ℂ) (hz : ‖z‖ < (1 / 2 : ℝ)) :
    (compactQuadratic : ℂ → ℝ) =ᶠ[𝓝 z] CanonicalKahlerPotential.quadraticPotential := by
  have hm : z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  filter_upwards [Metric.isOpen_ball.mem_nhds hm] with w hw
  exact compactQuadratic_near w (by simpa only [Metric.mem_ball, dist_zero_right] using hw)

/-- The compact scalar's actual codifferential is nonzero at zero. -/
theorem compactQuadratic_delta :
    deltaOne (euclideanMetric (E := ℂ)) (dFunction compactQuadratic) 0 = -2 := by
  rw [deltaOne_dFunction]
  have he := Δ_g_congr_of_eventuallyEq (euclideanMetric (E := ℂ))
    compactQuadratic.contMDiff CanonicalKahlerPotential.quadraticPotential.contMDiff
    (compactQuadratic_germ 0 (by norm_num))
  exact congrArg Neg.neg (he.trans (CanonicalKahlerPotential.quadraticPotential_laplacian 0))

/-- Local scalar germ gives the canonical dC value with the original negative-half sign. -/
theorem compactQuadratic_dc :
    asCovector (ComplexManifold.canonicalDC compactQuadratic) (1 / 4 : ℂ) Complex.I = 1 / 8 := by
  change ComplexManifold.canonicalDC compactQuadratic (1 / 4 : ℂ) (fun _ => Complex.I) = _
  have hv : (fun _ : Fin 1 => Complex.I) = ![Complex.I] := by ext i; fin_cases i; rfl
  rw [hv]
  erw [ComplexManifold.canonicalDC_apply]
  rw [CurvedMapEnergy.mvfderiv_congr_germ (compactQuadratic_germ (1 / 4 : ℂ) (by norm_num))]
  erw [CanonicalKahlerPotential.quadraticPotential_mvfderiv, CanonicalKahler.canonicalJ_model]
  norm_num [plane_real_inner]

/-- The compact scalar dC form is exactly negative half the produced core J action. -/
theorem dc_core_identity (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (hα : α.val = dFunction f) :
    ((-(1 / 2) : ℝ) • C α).val = ComplexManifold.canonicalDC f := by
  apply ContMDiffSection.ext
  intro z
  apply (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℂ) z) (F := ℝ) (0 : Fin 1)).symm.injective
  ext v
  change (-(1 / 2) : ℝ) * asCovector (C α).val z v =
    asCovector (ComplexManifold.canonicalDC f) z v
  rw [hA.1.1, hα]
  have h := congrArg (fun a => a z v) (CanonicalCovectorJ.canonicalDC_eq_jstar f)
  exact h.symm

/-- The fixed compact scalar has native compact support. -/
theorem compactQuadratic_hasCompactSupport : HasCompactSupport (compactQuadratic : ℂ → ℝ) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure compactQuadratic_support

/-- The actual derivative of the fixed compact scalar in the minimal form core. -/
def quadraticCore : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) :=
  ⟨dFunction compactQuadratic,
    compact_dFunction compactQuadratic compactQuadratic_hasCompactSupport⟩

/-- Its energy is strictly positive by the nonzero actual codifferential. -/
theorem quadraticCore_energy_pos :
    0 < coreEnergy (euclideanMetric (E := ℂ)) quadraticCore.val quadraticCore.val := by
  let g := euclideanMetric (E := ℂ)
  apply coreEnergy_pos g quadraticCore 0
  change 0 < twoFormPair g 0 (DifferentialForm.exteriorDerivative (dFunction compactQuadratic))
    (DifferentialForm.exteriorDerivative (dFunction compactQuadratic)) +
    deltaOne g (dFunction compactQuadratic) 0 * deltaOne g (dFunction compactQuadratic) 0
  rw [compactQuadratic_delta]
  have h := twoFormPair_self_nonneg g
    (DifferentialForm.exteriorDerivative (dFunction compactQuadratic)) 0
  linarith

/-- Literal bilinearity fixes the quarter normalization independently of model instances. -/
theorem half_energy (B : CoreMaps (euclideanMetric (E := ℂ))) (u : graphDomain B) :
    Minimal.energy B ((-(1 / 2) : ℝ) • u) ((-(1 / 2) : ℝ) • u) =
      Minimal.energy B u u / 4 := by
  let c : ℝ := -(1 / 2)
  let e : graphDomain B →L[ℝ] graphDomain B →L[ℝ] ℝ := Minimal.energy B
  have hr := (e (c • u)).map_smul c u
  have hl := congrArg (fun f : graphDomain B →L[ℝ] ℝ => f u) (e.map_smul c u)
  change e (c • u) (c • u) = c * e (c • u) u at hr
  change e (c • u) u = c * e u u at hl
  change e (c • u) (c • u) = e u u / 4
  exact hr.trans ((congrArg (fun x : ℝ => c * x) hl).trans (by dsimp [c]; ring))

/-- Scalar normalization in the actual compact form core. -/
theorem core_half_identity (a : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) :
    a = (-2 : ℝ) • ((-(1 / 2) : ℝ) • a) := by
  rw [smul_smul]
  norm_num

/-- Compatibility with the actual graph inclusion preserves scalar normalization. -/
theorem core_half_graph (B : CoreMaps (euclideanMetric (E := ℂ)))
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hc : ∀ a, H (coreInclusion B a) = coreInclusion B (C a))
    (a : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) :
    coreInclusion B ((-(1 / 2) : ℝ) • C a) = (-(1 / 2) : ℝ) • H (coreInclusion B a) := by
  rw [map_smul, hc]

/-- The resulting quarter-energy law is for the original physical compact-core integrals. -/
theorem core_half_energy (B : CoreMaps (euclideanMetric (E := ℂ)))
    (hF : ClosedFormContract B)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hc : ∀ a, H (coreInclusion B a) = coreInclusion B (C a))
    (he : ∀ u v, Minimal.energy B (H u) (H v) = Minimal.energy B u v)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) :
    coreEnergy (euclideanMetric (E := ℂ)) (((-(1 / 2) : ℝ) • C a).val)
      (((-(1 / 2) : ℝ) • C a).val) =
        coreEnergy (euclideanMetric (E := ℂ)) a.val a.val / 4 := by
  have ha := action_energy_core (euclideanMetric (E := ℂ)) B hF H he a
  have hb := hF.2.2.2.2.2.2.2.2.2.2.1 ((-(1 / 2) : ℝ) • C a) ((-(1 / 2) : ℝ) • C a)
  have hc' := core_half_graph B C H hc a
  have hh := congrArg (fun u : graphDomain B => Minimal.energy B u u) hc'
  exact hb.symm.trans (hh.trans ((half_energy B (H (coreInclusion B a))).trans
    (congrArg (fun x : ℝ => x / 4) ha)))

/-- The compact scalar retains the literal squared-norm profile on the open inner ball. -/
theorem compactQuadratic_norm_near (z : ℂ) (hz : ‖z‖ < (1 / 2 : ℝ)) :
    compactQuadratic z = ‖z‖ ^ 2 / 2 := by
  simpa only [Complex.sq_norm] using
    (compactQuadratic_near z hz).trans (CanonicalKahlerPotential.quadraticPotential_apply z)

/-- Assemble the fixed scalar model for any genuinely produced physical Hodge realization. -/
theorem dcCompact_forAction
    (hg : CanonicalCovectorJOriginal.IsKahler (euclideanMetric (E := ℂ)))
    (B : CoreMaps (euclideanMetric (E := ℂ)))
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hData : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hAction : CanonicalMinimalHodgeJOriginal.ActionContract
      (euclideanMetric (E := ℂ)) hg B C H) :
    CanonicalMinimalHodgeJOriginal.DCCompactScalarConsumer := by
  let a := quadraticCore
  let b := (-(1 / 2) : ℝ) • C a
  have hb : b.val = ComplexManifold.canonicalDC compactQuadratic :=
    dc_core_identity (euclideanMetric (E := ℂ)) hg B C H hAction compactQuadratic a rfl
  have hvalue : asCovector b.val (1 / 4 : ℂ) Complex.I = 1 / 8 := by
    rw [hb]
    exact compactQuadratic_dc
  have hgraph := core_half_graph B C H hAction.2.1.1 a
  have hquarter := core_half_energy B hData.2.2.1 C H hAction.2.1.1
    hAction.2.1.2.2.2.2.1 a
  have ha : a.val = DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunctionMap compactQuadratic) := rfl
  exact ⟨hg, B, C, H, compactQuadratic, a, b, hData, hAction,
    compactQuadratic_support, compactQuadratic_norm_near, ha, hb, core_half_identity (C a),
    hgraph, hvalue, quadraticCore_energy_pos, hquarter⟩

/-- The compact dC model is produced without any supplied physical or action hypothesis. -/
theorem dcCompactScalarConsumer : CanonicalMinimalHodgeJOriginal.DCCompactScalarConsumer := by
  have hg : CanonicalCovectorJOriginal.IsKahler (euclideanMetric (E := ℂ)) :=
    CanonicalKahlerPotential.euclideanPlane_isKahler
  obtain ⟨B, C, H, hData, hAction⟩ := (nativeContract (euclideanMetric (E := ℂ)) hg).2
  exact dcCompact_forAction hg B C H hData hAction

/-- All six genuine physical models with their literal original conjunction. -/
theorem consumerContract : CanonicalMinimalHodgeJOriginal.ConsumerContract :=
  ⟨flatCompactConsumer, curvedProductConsumer, complexScalarConsumer,
    dcCompactScalarConsumer, zeroDimensionConsumer, emptyConsumer⟩

universe uE uM
/-- The complete original family, including the actual minimal graph and all consumers. -/
theorem fullContract : CanonicalMinimalHodgeJOriginal.FullContract.{uE,uM} :=
  ⟨CanonicalMinimalHodgeJProof.geometricFamily, consumerContract⟩

/-- The same complete proved family under the frozen native spelling. -/
theorem nativeFullContract : CanonicalMinimalHodgeJNative.FullContract.{uE,uM} :=
  fullContract

end DifferentialGeometry.ComplexDifferential.CanonicalMinimalHodgeJConsumers
