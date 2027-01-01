import IndexTheory.Index.PhysicalGeometricDPlus4
import IndexTheory.Index.SmoothCovectorHodgeDual4
import Mathlib.Tactic.Linter

/-!
# Smooth surjectivity of the original physical d-plus onto imaginary self-dual sections

Every smooth section `s` of the original complex two-form coefficient bundle whose
values lie in the actual imaginary self-dual subspace `imaginarySelfDual ⊂ C6` is
the original physical imaginary d-plus of a smooth original covector `β` with
original minus-divergence `delta0 β = 0`.

The real self-dual two-form is the imaginary part of the original complex form of
`s`. Its real part vanishes because coordinates are literal frame evaluations, and
it is geometrically self-dual by the positive-frame star identity. The Coulomb
solution then comes from the owner's degree-two Green primitive, under the same
explicit supplied-class calibration and positive spin-frame premise as before.

This is a smooth statement: it gives neither a bounded inverse on the completed
H3/H4 carriers nor density of smooth sections in the completed target.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothImaginarySelfDualSurjection4
open Bundle DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexCotangent MetricComplexTwoForm4 MetricTwoFormRange4
open SmoothDPlus4 SmoothRealCodifferential4 SmoothOneFormCovector4 SmoothCovectorHodgeDual4
open SmoothSelfDualGreen4 PhysicalGeometricDPlus4 CalibratedNegativeHodge4 MetricPositiveFrameHodgeStar4
open IndexTheory.Donaldson IndexTheory.DeRham
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "R4" => EuclideanSpace ℝ (Fin 4)

section ImaginaryPart
variable {M : Type} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold I₄ ∞ M]

/-- Postcomposition of an original smooth complex two-form with the imaginary part. -/
def imaginaryPart (β : SmoothComplexTwoForm (I := I₄) (M := M)) : DifferentialForm I₄ M 2 where
  toFun x := Complex.imCLM.compContinuousAlternatingMap (β x)
  contMDiff_toFun := by
    intro x
    let ec := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℂ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I₄) ℂ
        (Bundle.Trivial M ℂ)) x
    let er := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I₄) ℝ
        (Bundle.Trivial M ℝ)) x
    rw [Bundle.Trivialization.contMDiffAt_section_iff er
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
    have hc := (Bundle.Trivialization.contMDiffAt_section_iff ec
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)).mp (β.contMDiff x)
    let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R4 ℂ ℝ (Fin 2) Complex.imCLM
    have h := A.contDiff.contMDiff.contMDiffAt.comp x hc
    apply h.congr_of_eventuallyEq
    filter_upwards [Filter.Eventually.of_forall (fun y : M => True.intro)] with y _
    dsimp only [er, ec, Function.comp_apply]
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    have hC : (trivializationAt ℂ (Bundle.Trivial M ℂ) x).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ ℂ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℂ y
    have hR : (trivializationAt ℝ (Bundle.Trivial M ℝ) x).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ ℝ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℝ y
    simp only [ContinuousAlternatingMap.inCoordinates, hC, hR]
    ext v
    rfl

@[simp] theorem imaginaryPart_apply (β : SmoothComplexTwoForm (I := I₄) (M := M)) (x : M)
    (v : Fin 2 → TangentSpace I₄ x) : imaginaryPart β x v = (β x v).im := rfl

/-- A purely imaginary complex form is `i` times its imaginary part. -/
theorem mapRealTwoForm_imaginaryPart (β : SmoothComplexTwoForm (I := I₄) (M := M))
    (hre : ∀ x v, (β x v).re = 0) :
    mapRealTwoForm (Complex.I • Complex.ofRealCLM) (imaginaryPart β) = β := by
  ext x v
  change Complex.I * ((β x v).im : ℂ) = β x v
  apply Complex.ext <;> simp [hre x v]

end ImaginaryPart

variable {M : Type} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold I₄ ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I₄ M ι) (g : SmoothRiemannianMetric I₄ M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I₄ (I₄).tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
    (C.baseSet i))

/-- In every metric coframe, conjugating a complex form conjugates its coordinates. -/
theorem tangentCoordinates_conj (x : M) (p : MetricTangentCoframe g x)
    (γ : TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℂ) (r : Fin 6) :
    tangentCoordinatesEquiv g x p (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap γ) r =
      star (tangentCoordinatesEquiv g x p γ r) := by
  simp only [tangentCoordinatesEquiv_apply]
  rfl

/-- The original complex form of a smooth imaginary-valued coefficient section is
purely imaginary. -/
theorem toComplexForm_re_eq_zero (s : ContMDiffSection I₄ C6 ∞ (complexCore C).Fiber)
    (hs : ∀ x, (s x : C6) ∈ imaginarySelfDual) (x : M) (v : Fin 2 → TangentSpace I₄ x) :
    (toComplexForm C g q hm hq s x v).re = 0 := by
  set T := tangentCoordinatesEquiv g x (q (C.indexAt x) x)
  set γ := toComplexForm C g q hm hq s x
  have hγ : T γ = s x := (fiberEquiv C g q x).apply_symm_apply (s x)
  have himag := ((mem_imaginarySelfDual (s x : C6)).mp (hs x)).1
  have hconj : Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap γ = -γ := by
    apply T.injective
    ext r
    rw [tangentCoordinates_conj, map_neg, hγ]
    exact himag r
  have h := congrArg (fun f : TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℂ => (f v).re) hconj
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_re,
    ContinuousAlternatingMap.neg_apply, Complex.neg_re] at h
  linarith

/-- The imaginary part of such a section is geometrically self-dual when the selected
spin frames are positive for `o`. -/
theorem imaginaryPart_selfDual (o : ManifoldOrientation I₄ M 4)
    (hp : ∀ x, (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      g (q (C.indexAt x) x)).orientation = o.orientation x)
    (s : ContMDiffSection I₄ C6 ∞ (complexCore C).Fiber)
    (hs : ∀ x, (s x : C6) ∈ imaginarySelfDual) :
    metricHodgeStarTwoForm g o (imaginaryPart (toComplexForm C g q hm hq s)) =
      imaginaryPart (toComplexForm C g q hm hq s) := by
  set α := imaginaryPart (toComplexForm C g q hm hq s)
  have hβ : mapRealTwoForm (Complex.I • Complex.ofRealCLM) α = toComplexForm C g q hm hq s :=
    mapRealTwoForm_imaginaryPart _ (toComplexForm_re_eq_zero C g q hm hq s hs)
  have hmap : mapRealTwoForm (Complex.I • Complex.ofRealCLM) (metricHodgeStarTwoForm g o α) =
      mapRealTwoForm (Complex.I • Complex.ofRealCLM) α := by
    ext x : 1
    apply (tangentCoordinatesEquiv g x (q (C.indexAt x) x)).injective
    rw [imaginary_star_coordinates g o α x _ (hp x), hβ]
    have hγ : tangentCoordinatesEquiv g x (q (C.indexAt x) x) (toComplexForm C g q hm hq s x) = s x :=
      (fiberEquiv C g q x).apply_symm_apply (s x)
    rw [hγ]
    exact ((mem_imaginarySelfDual (s x : C6)).mp (hs x)).2
  ext x v
  have h := congrArg (fun β : SmoothComplexTwoForm (I := I₄) (M := M) => (β x v).im) hmap
  simpa [mapRealTwoForm] using h

variable [CompactSpace M] [T2Space M] [SimplyConnectedSpace M]
  {κ : Type*} (Q : MetricCoframeCover g κ)
  (o : ManifoldOrientation I₄ M 4)
  (hp : ∀ x, (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    g (q (C.indexAt x) x)).orientation = o.orientation x)
  (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
  (hneg : PositiveDefinite (-intersectionForm u))
  (hcal : IsDeRhamFundamentalClass g o
    (OriginalSmoothCoefficientHomology.smoothCoefficientHomology I₄ 4 u))

include hp hu hneg hcal in
/-- Every smooth imaginary self-dual coefficient section is the original physical
d-plus of a smooth original Coulomb covector. -/
theorem smooth_imaginarySelfDual_surjective
    (s : ContMDiffSection I₄ C6 ∞ (complexCore C).Fiber)
    (hs : ∀ x, (s x : C6) ∈ imaginarySelfDual) :
    ∃ β : SmoothRealOneForm (I := I₄) (M := M),
      And (dPlus C g q hm hq β = s) (delta0 Q β = 0) := by
  set α := imaginaryPart (toComplexForm C g q hm hq s)
  refine ⟨toCovector (primitive g o α), ?_, ?_⟩
  · rw [dPlus_toCovector C g q hm hq o hp,
      primitive_rightInverse g o (selfDual_harmonic_eq_zero g o u hu hneg hcal) α
        (imaginaryPart_selfDual C g q hm hq o hp s hs),
      mapRealTwoForm_imaginaryPart _ (toComplexForm_re_eq_zero C g q hm hq s hs),
      from_toComplexForm]
  · exact delta_toCovector_eq_zero Q o _ (primitive_hodgeDual_closed g o α)

end IndexTheory.Index.SmoothImaginarySelfDualSurjection4
#lint- only unusedArguments simpNF checkType synTaut
