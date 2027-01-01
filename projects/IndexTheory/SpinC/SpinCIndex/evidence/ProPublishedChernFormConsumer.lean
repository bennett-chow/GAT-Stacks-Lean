import IndexTheory.Index.DeterminantCurvatureVariation4

/-! Normalize the actual determinant curvature as a real Chern--Weil two-form.
This constructs a differential form only; it does not identify its de Rham
class with an integral first Chern class or any supplied fundamental pairing. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
open IndexTheory.Index.SmoothDPlus4 IndexTheory.Index.MetricComplexTwoForm4
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ProPublishedChernFormConsumer

local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Fixed real-linear postcomposition in the actual alternating-form bundle. -/
def mapComplexTwoForm (L : ℂ →L[ℝ] ℝ) (θ : SmoothComplexTwoForm (I := I) (M := M)) :
    DifferentialForm I M 2 where
  toFun x := L.compContinuousAlternatingMap (θ x)
  contMDiff_toFun := by
    intro x
    let er := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x
    let ec := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℂ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℂ
        (Bundle.Trivial M ℂ)) x
    rw [Bundle.Trivialization.contMDiffAt_section_iff er
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
    have hr := (Bundle.Trivialization.contMDiffAt_section_iff ec
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)).mp (θ.contMDiff x)
    let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R4 ℂ ℝ (Fin 2) L
    have h := A.contDiff.contMDiff.contMDiffAt.comp x hr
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
    simp only [ContinuousAlternatingMap.inCoordinates,hC,hR]
    ext v
    rfl

@[simp] theorem mapComplexTwoForm_apply (L : ℂ →L[ℝ] ℝ)
    (θ : SmoothComplexTwoForm (I := I) (M := M)) (x : M) (v : Fin 2 → TangentSpace I x) :
    mapComplexTwoForm L θ x v = L (θ x v) := rfl

variable [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))

/-- The actual unitary determinant curvature is imaginary on every real pair. -/
theorem actualDeterminantCurvature_imaginary (x : M) (v : Fin 2 → TangentSpace I x) :
    star (curvatureForm g q hm hq β x v) = -curvatureForm g q hm hq β x v := by
  rw [curvatureForm_eq]
  change star (determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior β x v) =
    -(determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior β x v)
  rw [star_add, determinantCurvatureValue_imaginary, imaginaryExterior_imaginary]
  abel

/-- The real normalized curvature form c₁(A) = (i/2π) F_A.
No cohomological or integral realization is built into this definition. -/
def actualFirstChernForm : DifferentialForm I M 2 :=
  mapComplexTwoForm ((-(1 / (2 * Real.pi)) : ℝ) • Complex.imCLM)
    (curvatureSection g q hm hq β)

theorem actualFirstChernForm_apply (x : M) (v : Fin 2 → TangentSpace I x) :
    actualFirstChernForm g q hm hq β x v =
      -(1 / (2 * Real.pi)) * (curvatureForm g q hm hq β x v).im := rfl

/-- Exact normalization needed by the heat coefficient, for the same connection. -/
theorem actualFirstChernForm_normalization (x : M) (v : Fin 2 → TangentSpace I x) :
    curvatureForm g q hm hq β x v =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (actualFirstChernForm g q hm hq β x v : ℂ) := by
  have hi := congrArg Complex.re (actualDeterminantCurvature_imaginary g q hm hq β x v)
  have hre : (curvatureForm g q hm hq β x v).re = 0 := by
    simpa only [Complex.star_def, Complex.conj_re, Complex.neg_re, CharZero.eq_neg_self_iff] using hi
  apply Complex.ext
  · simp [actualFirstChernForm_apply, Complex.mul_re, hre]
  · simp [actualFirstChernForm_apply, Complex.mul_im, ← mul_assoc, Real.pi_ne_zero]

#check @mapComplexTwoForm
#print axioms mapComplexTwoForm
#check @mapComplexTwoForm_apply
#print axioms mapComplexTwoForm_apply
#check @actualDeterminantCurvature_imaginary
#print axioms actualDeterminantCurvature_imaginary
#check @actualFirstChernForm
#print axioms actualFirstChernForm
#check @actualFirstChernForm_apply
#print axioms actualFirstChernForm_apply
#check @actualFirstChernForm_normalization
#print axioms actualFirstChernForm_normalization

end IndexTheory.SpinCIndex.ProPublishedChernFormConsumer
