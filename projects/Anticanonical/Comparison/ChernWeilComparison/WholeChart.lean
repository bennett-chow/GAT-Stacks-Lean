/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.SpinCIndex.Applications.ComplexThomModelComparison
import IndexTheory.SpinCIndex.Applications.RelativeIntegrationExactComparison
import IndexTheory.SpinCIndex.Applications.RelativeIntegrationPullback
import IndexTheory.SpinCIndex.Applications.OpenSubsetExterior
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import IndexTheory.SpinCIndex.Applications.IntegralSmoothCoefficientNaturality
import SpinCIndex.CanonicalDeterminant.Air.ProComplexModelImageCanonical

/-! # The first Chern form on a whole line-bundle chart

In a unitary frame over a smooth base `U`, the normalized local connection
form `a` is real. We construct its cutoff curvature on the entire product
`U × ℂ` and give the primitive comparing it with the curvature model on ℂ.
The primitive vanishes where the fiber norm exceeds two. Relative integration
and the positive complex orientation identify the resulting degree-two class.
-/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.ChernWeilChart
open IndexTheory.SpinCIndex IndexTheory.DeRham
open RelativeSmoothIntegration RelativeIntegrationExactComparison RelativeIntegrationPullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U]
  [I.Boundaryless]
local notation "IT" => I.prod 𝓘(ℝ, ℂ)

def exterior : TopologicalSpace.Opens (U × ℂ) :=
  ⟨{p | 2 < ‖p.2‖}, isOpen_lt continuous_const (continuous_norm.comp continuous_snd)⟩

def baseForm (a : DifferentialForm I U 1) : DifferentialForm IT (U × ℂ) 1 :=
  DifferentialForm.pullback Prod.fst contMDiff_fst a

def fiberComplement : DifferentialForm IT (U × ℂ) 1 :=
  DifferentialForm.pullback Prod.snd contMDiff_snd ComplexCutoffForm.complementaryForm

def primitive (a : DifferentialForm I U 1) : DifferentialForm IT (U × ℂ) 1 :=
  DifferentialForm.wedge
    (DifferentialForm.ofFunction (fun p : U × ℂ => ComplexCutoffForm.radialCutoff p.2)
      (ComplexCutoffForm.radialCutoff_contDiff.contMDiff.comp contMDiff_snd)) (baseForm a)

def complementaryConnection (a : DifferentialForm I U 1) : DifferentialForm IT (U × ℂ) 1 :=
  baseForm a - primitive a + fiberComplement

def curvature (a : DifferentialForm I U 1) : DifferentialForm IT (U × ℂ) 2 :=
  DifferentialForm.pullback Prod.fst contMDiff_fst (DifferentialForm.exteriorDerivative a) -
    DifferentialForm.exteriorDerivative (complementaryConnection a)

def model : DifferentialForm IT (U × ℂ) 2 :=
  DifferentialForm.pullback Prod.snd contMDiff_snd ComplexCutoffForm.curvatureForm

theorem curvature_eq_model_add_exterior (a : DifferentialForm I U 1) :
    curvature a = model + DifferentialForm.exteriorDerivative (primitive a) := by
  unfold curvature complementaryConnection model ComplexCutoffForm.curvatureForm fiberComplement
  rw [DifferentialForm.exteriorDerivative_pullback]
  change _ - (DifferentialForm.exteriorDerivativeLinearMap (IM := IT) (M := U × ℂ) 1)
    (_ - _ + _) = (DifferentialForm.pullbackLinearMap Prod.snd contMDiff_snd 2) (-_) + _
  rw [map_add, map_sub, map_neg, ← DifferentialForm.exteriorDerivative_pullback]
  change DifferentialForm.pullback Prod.fst contMDiff_fst (DifferentialForm.exteriorDerivative a) -
    (DifferentialForm.exteriorDerivative (baseForm a) -
      DifferentialForm.exteriorDerivative (primitive a) +
      DifferentialForm.exteriorDerivative
        (DifferentialForm.pullback Prod.snd contMDiff_snd ComplexCutoffForm.complementaryForm)) =
    -DifferentialForm.pullback Prod.snd contMDiff_snd
      (DifferentialForm.exteriorDerivative ComplexCutoffForm.complementaryForm) +
      DifferentialForm.exteriorDerivative (primitive a)
  unfold baseForm
  rw [← DifferentialForm.exteriorDerivative_pullback, ← DifferentialForm.exteriorDerivative_pullback]
  abel

omit [I.Boundaryless] in
theorem primitive_vanishes (a : DifferentialForm I U 1) (p : U × ℂ)
    (hp : p ∈ exterior (U := U)) : primitive a p = 0 := by
  have hr := ComplexCutoffRelativeClass.radialCutoff_eq_zero_of_norm p.2 hp
  change ContinuousAlternatingMap.wedgeProduct
    (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IT p) (Fin 0)
      (ComplexCutoffForm.radialCutoff p.2)) (baseForm a p) (ContinuousLinearMap.mul ℝ ℝ) = 0
  rw [hr]
  have hz : ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace IT p) (Fin 0) (0 : ℝ) = 0 := by
    ext v
    simp
  rw [hz]
  change ContinuousAlternatingMap.wedgeProductL (ContinuousLinearMap.mul ℝ ℝ) 0 (baseForm a p) = 0
  simp

theorem model_closed : DifferentialForm.exteriorDerivative (model (I := I) (U := U)) = 0 := by
  unfold model
  rw [← DifferentialForm.exteriorDerivative_pullback,
    ComplexCutoffRelativeClass.curvatureForm_isClosed]
  exact (DifferentialForm.pullbackLinearMap (Prod.snd : U × ℂ → ℂ) contMDiff_snd 3).map_zero

omit [I.Boundaryless] in
theorem model_vanishes (p : U × ℂ) (hp : p ∈ exterior (U := U)) : model (I := I) p = 0 := by
  ext v
  change ComplexCutoffForm.curvatureForm p.2 _ = 0
  rw [ComplexCutoffRelativeClass.curvatureForm_vanishes_exterior p.2 hp]
  rfl

theorem curvature_closed (a : DifferentialForm I U 1) :
    DifferentialForm.exteriorDerivative (curvature a) = 0 := by
  rw [curvature_eq_model_add_exterior]
  change (DifferentialForm.exteriorDerivativeLinearMap (IM := IT) (M := U × ℂ) 2) (_ + _) = 0
  rw [map_add]
  change DifferentialForm.exteriorDerivative model +
    DifferentialForm.exteriorDerivative (DifferentialForm.exteriorDerivative (primitive a)) = 0
  rw [model_closed, DifferentialForm.exteriorDerivative_sq, add_zero]

theorem curvature_vanishes (a : DifferentialForm I U 1) (p : U × ℂ)
    (hp : p ∈ exterior (U := U)) : curvature a p = 0 := by
  have he : ∀ᶠ q in 𝓝 p, primitive a q = (0 : DifferentialForm IT (U × ℂ) 1) q := by
    filter_upwards [(exterior (U := U)).isOpen.mem_nhds hp] with q hq
    exact primitive_vanishes a q hq
  have hd := OpenSubsetExterior.exteriorDerivative_congr (primitive a) 0 p he
  have hz : DifferentialForm.exteriorDerivative (0 : DifferentialForm IT (U × ℂ) 1) = 0 :=
    (DifferentialForm.exteriorDerivativeLinearMap (IM := IT) (M := U × ℂ) 1).map_zero
  rw [hz] at hd
  rw [curvature_eq_model_add_exterior, DifferentialForm.add_apply, model_vanishes p hp, hd]
  simp

def curvatureRelativeClass (a : DifferentialForm I U 1) :
    relCohomology IT (U × ℂ) (exterior (U := U) : Set (U × ℂ)) 2 :=
  integrationClass _ 2 (curvature a) (curvature_vanishes a) (curvature_closed a)

theorem snd_mapsTo_exterior : MapsTo (Prod.snd : U × ℂ → ℂ)
    (exterior (U := U) : Set (U × ℂ)) ComplexCutoffRelativeClass.exterior := fun _ hp => hp

/-- Equality in the existing smooth relative singular cohomology on the whole chart. -/
theorem curvatureRelativeClass_eq_model (a : DifferentialForm I U 1) :
    curvatureRelativeClass a =
      relCohomologyMap (Prod.snd : U × ℂ → ℂ) contMDiff_snd (snd_mapsTo_exterior (U := U)) 2
        ComplexCutoffRelativeClass.curvatureRelativeClass := by
  change integrationClass (exterior (U := U)) 2 (curvature a)
    (curvature_vanishes a) (curvature_closed a) = _
  have hmodel := integrationClass_pullback (I := IT) (J := 𝓘(ℝ, ℂ))
    (exterior (U := U) : Set (U × ℂ))
    (ComplexCutoffRelativeClass.exterior : Set ℂ) (Prod.snd : U × ℂ → ℂ)
    contMDiff_snd (snd_mapsTo_exterior (U := U))
    2 ComplexCutoffForm.curvatureForm ComplexCutoffRelativeClass.curvatureForm_vanishes_exterior
    ComplexCutoffRelativeClass.curvatureForm_isClosed
    (model_vanishes (I := I) (U := U)) (model_closed (I := I) (U := U))
  have hexact := integrationClass_eq_of_sub_eq_exterior
    (exterior (U := U) : Set (U × ℂ)) 1 (curvature a) (model (I := I) (U := U))
    (curvature_vanishes a) (model_vanishes (I := I) (U := U))
    (curvature_closed a) (model_closed (I := I) (U := U)) (primitive a)
    (primitive_vanishes a)
    (show curvature a - model = DifferentialForm.exteriorDerivative (primitive a) by
      rw [curvature_eq_model_add_exterior]; abel)
  exact hexact.trans hmodel

open DifferentialGeometry.Topology IntegralSmoothCohomologyMap IntegralParamOrientation
open ComplexThomTestSimplex
/-- An independently positively normalized integral model class has the constructed
connection curvature as its whole-chart real coefficient image. -/
theorem forward_image_positive_model (a : DifferentialForm I U 1)
    (t : integralRelativeCohomology 2 ({(0 : ℂ)}ᶜ : Set ℂ))
    (ht : integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute ({(0 : ℂ)}ᶜ : Set ℂ) 2 0 t
        (orientedModelLocalClass complexOrientation 0)) = 1) :
    relativeMap IT (M := U × ℂ) (exterior (U := U) : Set (U × ℂ)) 2
      (integralRelativeCohomologyMap (A := (exterior (U := U) : Set (U × ℂ)))
        (B := (ComplexCutoffRelativeClass.exterior : Set ℂ)) 2
        ⟨(Prod.snd : U × ℂ → ℂ), continuous_snd⟩ (snd_mapsTo_exterior (U := U))
        (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ)
          ComplexThomIntegralTestCycle.exterior_subset_punctured t)) =
      curvatureRelativeClass a := by
  have hn := IntegralSmoothCoefficientNaturality.relativeMap_natural
    (I := IT) (J := 𝓘(ℝ, ℂ)) (exterior (U := U) : Set (U × ℂ))
    (ComplexCutoffRelativeClass.exterior : Set ℂ) (Prod.snd : U × ℂ → ℂ)
    contMDiff_snd (snd_mapsTo_exterior (U := U)) 2
    (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ)
      ComplexThomIntegralTestCycle.exterior_subset_punctured t)
  have hm := ComplexThomModelComparison.forward_relative_image_of_positive_normalization t ht
  exact hn.trans ((congrArg
    (relCohomologyMap (Prod.snd : U × ℂ → ℂ) contMDiff_snd
      (snd_mapsTo_exterior (U := U)) 2) hm).trans (curvatureRelativeClass_eq_model a).symm)

/-- The positively oriented integral Thom class of the complex line, pulled
back to the whole product chart and changed to real coefficients, is the
relative curvature class of every smooth local unitary connection form. -/
theorem positiveThomClass_image_on_chart (a : DifferentialForm I U 1) :
    relativeMap IT (M := U × ℂ) (exterior (U := U) : Set (U × ℂ)) 2
      (integralRelativeCohomologyMap (A := (exterior (U := U) : Set (U × ℂ)))
        (B := (ComplexCutoffRelativeClass.exterior : Set ℂ)) 2
        ⟨(Prod.snd : U × ℂ → ℂ), continuous_snd⟩ (snd_mapsTo_exterior (U := U))
        (integralRelativeCohomologyMap 2 (ContinuousMap.id ℂ)
          ComplexThomIntegralTestCycle.exterior_subset_punctured
          SpinCIndexProComplexCalibration.positiveThomClass)) = curvatureRelativeClass a := by
  apply forward_image_positive_model a
  rw [← SpinCIndexProComplexModelImage.positiveGenerator_eq_positiveLocalClass]
  exact SpinCIndexProComplexCalibration.positiveThomClass_cap_positiveGenerator

end RicciFlow.ChernWeilChart
