/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients
import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Bundle.Hom

/-!
# The metric of a positive real (1,1)-form

A smooth tangent endomorphism squaring to minus the identity and an invariant
positive smooth two-form determine a unique smooth Riemannian metric, with
`g(v,w) = omega(v,Jw)`. Smoothness and bounded unit balls are derived here.
An indexed family has no time regularity assertion. Closedness, integrability,
and construction of the original geometric inputs are separate obligations.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private local instance dualNorm : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance dualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance bilinNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance bilinSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private def twoFormCurry :
    (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (E [×1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin 2 => E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

private theorem twoFormCurry_apply
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) : twoFormCurry a v w = a ![v, w] := by
  change a (Fin.cons v (fun _ : Fin 1 => w)) = a ![v, w]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The continuous bilinear map underlying a genuine smooth two-form. -/
def DifferentialForm.toBilinear (omega : DifferentialForm I M 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  twoFormCurry (omega x)

/-- Currying a two-form preserves its ordered evaluation. -/
@[simp] theorem DifferentialForm.toBilinear_apply (omega : DifferentialForm I M 2)
    (x : M) (v w : TangentSpace I x) :
    omega.toBilinear x v w = omega x ![v, w] :=
  twoFormCurry_apply _ _ _

/-- The two-form's bilinear section is smooth in the actual tangent bundle. -/
theorem DifferentialForm.contMDiff_toBilinear (omega : DifferentialForm I M 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (omega.toBilinear x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have hω := (contMDiffAt_section x₀).mp (omega.contMDiff_toFun x₀)
  let L := twoFormCurry (E := E)
  have hL := L.contMDiffAt.comp x₀ hω
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  ext v w
  dsimp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply]
  rw [BilinearForm.trivializationAt_apply x₀ hx, DifferentialForm.toBilinear_apply,
    continuousAlternatingMap_trivializationAt_apply]
  change _ = (twoFormCurry _ v w)
  rw [twoFormCurry_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Twisting the second argument of a two-form by a smooth tangent endomorphism. -/
def DifferentialForm.twistedBilinear (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((omega.toBilinear x).flip.comp (J x)).flip

/-- Evaluation of the twisted bilinear field. -/
@[simp] theorem DifferentialForm.twistedBilinear_apply (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    omega.twistedBilinear J x v w = omega x ![v, J x w] := by
  exact omega.toBilinear_apply x v (J x w)

/-- Smoothness of the twisted field follows from genuine bundle composition. -/
theorem DifferentialForm.contMDiff_twistedBilinear (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (omega.twistedBilinear J x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have hω := (contMDiffAt_section x₀).mp (omega.contMDiff_toBilinear x₀)
  have hJ := (contMDiffAt_section x₀).mp (J.contMDiff_toFun x₀)
  let flip : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h := flip.contMDiffAt.comp x₀ ((flip.contMDiffAt.comp x₀ hω).clm_comp hJ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  ext v w
  dsimp only [Function.comp_apply]
  rw [BilinearForm.trivializationAt_apply x₀ hx]
  change omega.toBilinear x
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
      (J x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w)) =
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
      ⟨x, omega.toBilinear x⟩).2 v
        (((trivializationAt (E →L[ℝ] E)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y) x₀) ⟨x, J x⟩).2 w)
  rw [BilinearForm.trivializationAt_apply x₀ hx,
    hom_trivializationAt_apply (RingHom.id ℝ)]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt _ hx]

/-- Alternation gives skew symmetry of the associated bilinear form. -/
theorem DifferentialForm.toBilinear_skew (omega : DifferentialForm I M 2)
    (x : M) (v w : TangentSpace I x) :
    omega.toBilinear x v w = -omega.toBilinear x w v := by
  have hdiag (u : TangentSpace I x) : omega.toBilinear x u u = 0 := by
    rw [DifferentialForm.toBilinear_apply]
    exact (omega x).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have h := hdiag (v + w)
  simp only [map_add, _root_.add_apply] at h
  rw [hdiag v, hdiag w] at h
  linarith

/-- A real (1,1)-form gives a symmetric form after twisting by its complex structure. -/
theorem DifferentialForm.twistedBilinear_symm (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v)
    (hinv : ∀ (x : M) (v w : TangentSpace I x),
      omega x ![J x v, J x w] = omega x ![v, w])
    (x : M) (v w : TangentSpace I x) :
    omega.twistedBilinear J x v w = omega.twistedBilinear J x w v := by
  change omega.toBilinear x v (J x w) = omega.toBilinear x w (J x v)
  have h : omega.toBilinear x (J x v) (J x (J x w)) =
      omega.toBilinear x v (J x w) := by
    simpa only [DifferentialForm.toBilinear_apply] using hinv x v (J x w)
  calc
    omega.toBilinear x v (J x w) = -omega.toBilinear x (J x v) w := by
      simpa only [hJ x w, map_neg] using h.symm
    _ = omega.toBilinear x w (J x v) := (omega.toBilinear_skew x w (J x v)).symm

variable [FiniteDimensional ℝ E]

/-- Construct the actual metric of a smooth positive real (1,1)-form.
The unit-ball boundedness and bundle smoothness are proved, not supplied. -/
def metricOfPositiveReal11Form
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (omega : DifferentialForm I M 2)
    (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v)
    (hinv : ∀ (x : M) (v w : TangentSpace I x),
      omega x ![J x v, J x w] = omega x ![v, w])
    (hpos : ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < omega x ![v, J x v]) : SmoothRiemannianMetric I M where
  inner := omega.twistedBilinear J
  symm := omega.twistedBilinear_symm J hJ hinv
  pos x v hv := by simpa only [DifferentialForm.twistedBilinear_apply] using hpos x v hv
  isVonNBounded x := Geometry.posDef_isVonNBounded (E := TangentSpace I x)
    (omega.twistedBilinear J x)
    (by
      intro v hv
      exact lt_of_lt_of_eq (hpos x v hv) (omega.twistedBilinear_apply J x v v).symm)
  contMDiff := omega.contMDiff_twistedBilinear J

variable
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (omega : DifferentialForm I M 2)
    (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v)
    (hinv : ∀ (x : M) (v w : TangentSpace I x),
      omega x ![J x v, J x w] = omega x ![v, w])
    (hpos : ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < omega x ![v, J x v])

/-- The constructed metric has exactly the prescribed inner product. -/
@[simp] theorem metricOfPositiveReal11Form_inner (x : M) (v w : TangentSpace I x) :
    (metricOfPositiveReal11Form J omega hJ hinv hpos).inner x v w =
      omega x ![v, J x w] := omega.twistedBilinear_apply J x v w

/-- Recover the original two-form from the constructed metric and the same J. -/
theorem metricOfPositiveReal11Form_inverse_form (x : M) (v w : TangentSpace I x) :
    omega x ![v, w] = (metricOfPositiveReal11Form J omega hJ hinv hpos).inner x (J x v) w := by
  rw [metricOfPositiveReal11Form_inner, hinv]

/-- The same complex structure preserves the constructed metric. -/
theorem metricOfPositiveReal11Form_J_isometry (x : M) (v w : TangentSpace I x) :
    (metricOfPositiveReal11Form J omega hJ hinv hpos).inner x (J x v) (J x w) =
      (metricOfPositiveReal11Form J omega hJ hinv hpos).inner x v w := by
  rw [← metricOfPositiveReal11Form_inverse_form, metricOfPositiveReal11Form_inner]

/-- The evaluation law alone characterizes the resulting metric. -/
theorem metricOfPositiveReal11Form_unique (g : SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = omega x ![v, J x w]) :
    g = metricOfPositiveReal11Form J omega hJ hinv hpos := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [hg, metricOfPositiveReal11Form_inner]

include hJ in
/-- The complete approved existence/uniqueness family with arbitrary index type.
No topology or regularity in the index is claimed. -/
theorem existsUnique_metricFamily_of_positive_real11Form
    (Time : Type*) (forms : Time → DifferentialForm I M 2)
    (hinvs : ∀ (t : Time) (x : M) (v w : TangentSpace I x),
      forms t x ![J x v, J x w] = forms t x ![v, w])
    (hposs : ∀ (t : Time) (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < forms t x ![v, J x v]) :
    ∃! G : Time → SmoothRiemannianMetric I M,
      (∀ (t : Time) (x : M) (v w : TangentSpace I x),
        (G t).inner x v w = forms t x ![v, J x w]) ∧
      (∀ (t : Time) (x : M) (v w : TangentSpace I x),
        forms t x ![v, w] = (G t).inner x (J x v) w) ∧
      (∀ (t : Time) (x : M) (v w : TangentSpace I x),
        (G t).inner x (J x v) (J x w) = (G t).inner x v w) := by
  let G := fun t => metricOfPositiveReal11Form J (forms t) hJ (hinvs t) (hposs t)
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t; exact metricOfPositiveReal11Form_inner J (forms t) hJ (hinvs t) (hposs t)
  · intro t; exact metricOfPositiveReal11Form_inverse_form J (forms t) hJ (hinvs t) (hposs t)
  · intro t; exact metricOfPositiveReal11Form_J_isometry J (forms t) hJ (hinvs t) (hposs t)
  · intro G' hG'
    funext t
    exact metricOfPositiveReal11Form_unique J (forms t) hJ (hinvs t) (hposs t) (G' t)
      (hG'.1 t)

end DifferentialGeometry
