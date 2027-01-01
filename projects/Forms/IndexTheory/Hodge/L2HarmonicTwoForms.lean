import DifferentialGeometry.Tensor.Exterior.Basic
import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Geometry.MetricFormCauchySchwarz
import IndexTheory.Algebra.InvolutionInertia

/-!
# `L²` harmonic two-forms on a (possibly noncompact) oriented Riemannian four-manifold (E2)

* `l2HarmonicTwoForms g o`: smooth two-forms `ω` with `dω = 0`, `d⋆ω = 0` and `∫ |ω|² < ∞`.
* `l2HarmonicStar`: the Hodge star, an involution of this space.
* `l2HarmonicInner`: the `L²` inner product (positive definite), and
  `l2HarmonicWedgePairing = l2HarmonicInner ∘ (id × ⋆)`, which is `(ω, η) ↦ ∫ ω ∧ η`
  (`l2HarmonicWedgePairing_apply`).
* `sigPos_l2HarmonicWedgePairing`, `sigNeg_l2HarmonicWedgePairing`: when the space is finite
  dimensional, the positive and negative indices of the wedge pairing are the dimensions of the
  self-dual and anti-self-dual `L²` harmonic forms.
-/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm MeasureTheory Set
open DifferentialGeometry.Integral.Measure Module.End
open scoped Manifold ContDiff

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem abs_metricExteriorInnerAt_le_half_add {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    |metricExteriorInnerAt g x a b| ≤
      (metricExteriorInnerAt g x a a + metricExteriorInnerAt g x b b) / 2 := by
  have hcs := metricExteriorInnerAt_sq_le g x a b
  have ha := metricExteriorInnerAt_self_nonneg g x a
  have hb := metricExteriorInnerAt_self_nonneg g x b
  have h2 : (metricExteriorInnerAt g x a b) ^ 2 ≤
      ((metricExteriorInnerAt g x a a + metricExteriorInnerAt g x b b) / 2) ^ 2 := by
    nlinarith [sq_nonneg (metricExteriorInnerAt g x a a - metricExteriorInnerAt g x b b)]
  have h3 := sq_le_sq.mp h2
  rwa [abs_of_nonneg (by positivity :
    0 ≤ (metricExteriorInnerAt g x a a + metricExteriorInnerAt g x b b) / 2)] at h3

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem metricExteriorInnerAt_add_self {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (a + b) (a + b) = metricExteriorInnerAt g x a a +
      metricExteriorInnerAt g x a b + metricExteriorInnerAt g x b a +
        metricExteriorInnerAt g x b b := by
  rw [metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x a (a + b),
    metricExteriorInnerAt_symm g x b (a + b), metricExteriorInnerAt_add_left,
    metricExteriorInnerAt_add_left]
  ring

variable (g : SmoothRiemannianMetric I M)

omit [I.Boundaryless] in
/-- The pointwise pairing of two square-integrable forms is integrable. -/
theorem integrable_metricExteriorInnerAt_of_sq {k : ℕ} {α β : DifferentialForm I M k}
    (hα : Integrable (fun x => metricExteriorInnerAt g x (α x) (α x))
      (riemannianVolumeMeasure (I := I) (M := M) g))
    (hβ : Integrable (fun x => metricExteriorInnerAt g x (β x) (β x))
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Integrable (fun x => metricExteriorInnerAt g x (α x) (β x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  refine Integrable.mono' ((hα.add hβ).div_const 2)
    (contMDiff_metricExteriorInnerAt g α β).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_metricExteriorInnerAt_le_half_add g x (α x) (β x)

variable (o : ManifoldOrientation I M 4)

/-- **`L²` harmonic two-forms**: closed, coclosed and square integrable. -/
def l2HarmonicTwoForms : Submodule ℝ (DifferentialForm I M 2) where
  carrier := {w | And (exteriorDerivative w = 0)
    (And (exteriorDerivative (metricHodgeStarTwoForm g o w) = 0)
      (Integrable (fun x => metricExteriorInnerAt g x (w x) (w x))
        (riemannianVolumeMeasure (I := I) (M := M) g)))}
  zero_mem' := by
    refine ⟨(exteriorDerivativeLinearMap (IM := I) (M := M) 2).map_zero, ?_, ?_⟩
    · rw [map_zero]
      exact (exteriorDerivativeLinearMap (IM := I) (M := M) 2).map_zero
    · simp only [ContMDiffSection.coe_zero, Pi.zero_apply, metricExteriorInnerAt_zero_left]
      exact integrable_zero _ _ _
  add_mem' {α β} hα hβ := by
    refine ⟨?_, ?_, ?_⟩
    · change exteriorDerivativeLinearMap 2 (α + β) = 0
      rw [map_add]
      change exteriorDerivative α + exteriorDerivative β = 0
      rw [hα.1, hβ.1, add_zero]
    · rw [map_add]
      change exteriorDerivativeLinearMap 2 (metricHodgeStarTwoForm g o α +
        metricHodgeStarTwoForm g o β) = 0
      rw [map_add]
      change exteriorDerivative (metricHodgeStarTwoForm g o α) +
        exteriorDerivative (metricHodgeStarTwoForm g o β) = 0
      rw [hα.2.1, hβ.2.1, add_zero]
    · have hab := integrable_metricExteriorInnerAt_of_sq g hα.2.2 hβ.2.2
      have hba := integrable_metricExteriorInnerAt_of_sq g hβ.2.2 hα.2.2
      refine (((hα.2.2.add hab).add hba).add hβ.2.2).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, DifferentialForm.add_apply]
      rw [metricExteriorInnerAt_add_self]
  smul_mem' c α hα := by
    refine ⟨?_, ?_, ?_⟩
    · change exteriorDerivativeLinearMap 2 (c • α) = 0
      rw [map_smul]
      change c • exteriorDerivative α = 0
      rw [hα.1, smul_zero]
    · rw [map_smul]
      change exteriorDerivativeLinearMap 2 (c • metricHodgeStarTwoForm g o α) = 0
      rw [map_smul]
      change c • exteriorDerivative (metricHodgeStarTwoForm g o α) = 0
      rw [hα.2.1, smul_zero]
    · refine (hα.2.2.const_mul (c * c)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [DifferentialForm.smul_apply, metricExteriorInnerAt_smul_left]
      rw [metricExteriorInnerAt_symm g x (α x) (c • α x), metricExteriorInnerAt_smul_left,
        metricExteriorInnerAt_symm g x (α x)]
      ring

theorem star_mem_l2HarmonicTwoForms {w : DifferentialForm I M 2}
    (hw : w ∈ l2HarmonicTwoForms g o) :
    metricHodgeStarTwoForm g o w ∈ l2HarmonicTwoForms g o := by
  refine ⟨hw.2.1, ?_, ?_⟩
  · rw [metricHodgeStarTwoForm_apply_twice]
    exact hw.1
  · refine hw.2.2.congr (Filter.Eventually.of_forall fun x => ?_)
    exact (metricExteriorInnerAt_hodgeStarTwoForm g o w w x).symm

/-- The Hodge star on `L²` harmonic two-forms. -/
def l2HarmonicStar : Module.End ℝ (l2HarmonicTwoForms g o) :=
  ((metricHodgeStarTwoForm g o).toLinearMap.comp (l2HarmonicTwoForms g o).subtype).codRestrict _
    fun w => star_mem_l2HarmonicTwoForms g o w.2

theorem l2HarmonicStar_coe (w : l2HarmonicTwoForms g o) :
    ((l2HarmonicStar g o w : l2HarmonicTwoForms g o) : DifferentialForm I M 2) =
      metricHodgeStarTwoForm g o w := rfl

theorem l2HarmonicStar_involutive : Function.Involutive (l2HarmonicStar g o) := fun w =>
  Subtype.ext (metricHodgeStarTwoForm_apply_twice g o w)

theorem metricFormL2Inner_add_left_of_mem {α β γ : DifferentialForm I M 2}
    (hα : α ∈ l2HarmonicTwoForms g o) (hβ : β ∈ l2HarmonicTwoForms g o)
    (hγ : γ ∈ l2HarmonicTwoForms g o) :
    metricFormL2Inner g (α + β) γ = metricFormL2Inner g α γ + metricFormL2Inner g β γ := by
  simp only [metricFormL2Inner, DifferentialForm.add_apply, metricExteriorInnerAt_add_left]
  exact integral_add (integrable_metricExteriorInnerAt_of_sq g hα.2.2 hγ.2.2)
    (integrable_metricExteriorInnerAt_of_sq g hβ.2.2 hγ.2.2)

/-- The `L²` inner product on `L²` harmonic two-forms. -/
def l2HarmonicInner : LinearMap.BilinForm ℝ (l2HarmonicTwoForms g o) :=
  LinearMap.mk₂ ℝ (fun a b => metricFormL2Inner g (a : DifferentialForm I M 2) b)
    (fun a b c => metricFormL2Inner_add_left_of_mem g o a.2 b.2 c.2)
    (fun c a b => metricFormL2Inner_smul_left g c _ _)
    (fun a b c => by
      change metricFormL2Inner g _ ((b : DifferentialForm I M 2) + (c : DifferentialForm I M 2)) = _
      rw [metricFormL2Inner_symm, metricFormL2Inner_add_left_of_mem g o b.2 c.2 a.2,
        metricFormL2Inner_symm g (b : DifferentialForm I M 2),
        metricFormL2Inner_symm g (c : DifferentialForm I M 2)])
    (fun c a b => metricFormL2Inner_smul_right g c _ _)

theorem l2HarmonicInner_apply (a b : l2HarmonicTwoForms g o) :
    l2HarmonicInner g o a b = metricFormL2Inner g (a : DifferentialForm I M 2) b := rfl

theorem l2HarmonicInner_posDef :
    (LinearMap.BilinMap.toQuadraticMap (l2HarmonicInner g o)).PosDef := by
  intro w hw
  change 0 < metricFormL2Inner g (w : DifferentialForm I M 2) w
  let _ := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  apply lt_of_le_of_ne (integral_nonneg fun x => metricExteriorInnerAt_self_nonneg g x _)
  intro h
  apply hw
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => metricExteriorInnerAt_self_nonneg g x ((w : DifferentialForm I M 2) x))
    w.2.2.2).mp h.symm
  have he := (contMDiff_metricExteriorInnerAt g (w : DifferentialForm I M 2) w).continuous.ae_eq_iff_eq
    (riemannianVolumeMeasure (I := I) (M := M) g) continuous_const |>.mp hae
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  exact (metricExteriorInnerAt_self_eq_zero g x _).mp (congrFun he x)

/-- **The wedge pairing on `L²` harmonic two-forms**, `(w, η) ↦ ⟨w, ⋆η⟩_{L²} = ∫ w ∧ η`. -/
def l2HarmonicWedgePairing : LinearMap.BilinForm ℝ (l2HarmonicTwoForms g o) :=
  (l2HarmonicInner g o).compl₂ (l2HarmonicStar g o)

theorem l2HarmonicWedgePairing_apply (a b : l2HarmonicTwoForms g o) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; norm_num)
    l2HarmonicWedgePairing g o a b =
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) (a : DifferentialForm I M 2)
        (b : DifferentialForm I M 2)) := by
  intro _
  rw [integralTopForm_wedge_twoForm]
  rfl

/-- The positive index of the `L²` wedge pairing is the dimension of the self-dual `L²` harmonic
forms (finite-dimensional case). -/
theorem sigPos_l2HarmonicWedgePairing [FiniteDimensional ℝ (l2HarmonicTwoForms g o)] :
    sigPos (LinearMap.BilinMap.toQuadraticMap (l2HarmonicWedgePairing g o)) =
      Module.finrank ℝ (eigenspace (l2HarmonicStar g o) 1) :=
  LinearMap.sigPos_bilin_comp_of_involutive _ (l2HarmonicInner_posDef g o) _
    (l2HarmonicStar_involutive g o)

/-- The negative index is the dimension of the anti-self-dual `L²` harmonic forms. -/
theorem sigNeg_l2HarmonicWedgePairing [FiniteDimensional ℝ (l2HarmonicTwoForms g o)] :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (l2HarmonicWedgePairing g o)) =
      Module.finrank ℝ (eigenspace (l2HarmonicStar g o) (-1)) :=
  LinearMap.sigNeg_bilin_comp_of_involutive _ (l2HarmonicInner_posDef g o) _
    (l2HarmonicStar_involutive g o)

end IndexTheory
