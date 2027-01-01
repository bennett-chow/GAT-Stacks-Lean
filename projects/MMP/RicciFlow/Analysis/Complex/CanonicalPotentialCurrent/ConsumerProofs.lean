/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper2, Claude-assisted)
-/
/-
Unit P3b (the related development): repair of the frozen P3 `ConsumerProofs.lean`
(seal 27f9ef99…, file sha 2bca87b5…); final run elaborated. No `sorry`, `admit`, `axiom`,
`native_decide` or placeholder proof, and no hypothesis containing its own conclusion. Same
declarations and statements as P3; nothing weakened; every witness produced.

P3b changes (see the project notes and the project notes):
* The imports `…PositiveReal11VolumeDensity`, `…PositiveReal11Metric` and
  `…ComplexMixedTraceVolume` (outside the frozen provider closure) are removed.
* §0a: PRIVATE FAITHFUL COPY of the minimal production `metricOfPositiveReal11Form`
  construction (`PositiveReal11Metric.lean` l.20–188 at 2eb2095a), used only by `modelMetric`.
* §0b: PRIVATE FAITHFUL COPY of the `standardComplexTwoForm` basics
  (`PositiveReal11VolumeDensity.lean` l.60–110, l.154–157 at 2eb2095a).
* `J_model_apply` from the parent's `canonicalJ_isComplexI` (frozen parent L1, `JPullback`).
* `wedge_std_value_ne_zero` from `ContinuousAlternatingMap.normalized_twoFormWedgePower_ne_zero`
  (`RicciFlow.LinearAlgebra.CompatibleTwoFormVolume`, frozen provider).
* `currentValue_zero_neg` from the parent's `weightedTopIntegral_const_mul`.
* The model values are transported to `Cn k` by `let` + `change` before any `rw` (P3 erratum).
* Minimal section variables (`unusedSectionVars`); `change` for `show`; non-deprecated names.

Base statement sources (read-only, A05), under project notes
* CanonicalPotentialCurrent.lean 2cdcd1b9…0507;
* CanonicalPotentialCurrentOriginal.lean 9e4bc3ce…1a38;
* CanonicalPotentialCurrentConsumers.lean 49272355…91fe.
P1r (PositiveCone), P2r (PositivityStokes) and the parent modules are used BY NAME.

Contents.
* Proofs of the seven consumer statements, each with its PRODUCED witnesses:
  C1SmoothNonzeroDdc, C2ConstantPotential, C3QuadraticBumpSign, C4VaryingBackground,
  C5DimensionOnePairing, B0DimensionZero and B0EmptyCarrier.
* `familyAppliesToConsumers : FamilyAppliesToConsumers`, a GENUINE derivation from
  `FullFamilyContract.{0,0}`. Each positive-dimensional consumer takes its J-pullback witness
  (and, where needed, Outputs 1, 2 and 4) from `LocalFamilyAt` of the model `Cn k` or of the
  given compact curve. It is not `fun _ => allConsumers`.
* Constructed here: the quadratic-smoothness witness, the ddᶜ‖z‖² formula, the model metric,
  the bump test forms and the nonzero pairing witness.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrentOriginal
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrentConsumers
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.PositiveCone
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.TopIntegralNonneg
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.PositivityStokes
import RicciFlow.Analysis.Complex.ManifoldDc
import RicciFlow.Analysis.Complex.ManifoldDcChart
import RicciFlow.Analysis.Integration.ChartTopFormIntegral
import RicciFlow.Analysis.Integration.ChartCompactSupportStokes
import RicciFlow.LinearAlgebra.CompatibleTwoFormVolume
-- (P3b) The production imports of `PositiveReal11Metric` (for the private copy §0a):
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients
import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Bundle.Hom
-- (P3b) Explicit Mathlib imports of the private copy §0b (`detRowAlternating`, `matrix_det`):
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
-- Parent L1 / L3 modules (named only, not implemented here):
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Cast
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDc
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Support
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.WeightedIntegral

/-!
# Genuine proofs of the consumers of the canonical potential current (P3b)
-/

noncomputable section

/-! ## §0a (P3b) Private faithful copy: the metric of a positive real (1,1)-form

Source: `RicciFlow/Analysis/Complex/PositiveReal11Metric.lean` at fixed HEAD 2eb2095a
(sha256 42ca51704312ee9da722429c5271a45be2d8c2d946a42dc32654efcf3195bc4b), lines 20–188:
context l.20–31, local normed instances l.33–40, `twoFormCurry` l.42–48, `twoFormCurry_apply`
l.50–55, `DifferentialForm.toBilinear` l.57–60, `toBilinear_apply` l.62–66,
`contMDiff_toBilinear` l.68–88, `twistedBilinear` l.90–95, `twistedBilinear_apply` l.97–103,
`contMDiff_twistedBilinear` l.105–135, `toBilinear_skew` l.137–147, `twistedBilinear_symm`
l.149–165, `metricOfPositiveReal11Form` l.167–188. Only `metricOfPositiveReal11Form` is used
(by `modelMetric`); the rest are its dependencies. Non-semantic changes only: every declaration
is `private`; the two `@[simp]` attributes are dropped; generalized field notation on these
private names (`omega.toBilinear x`, …) is written as explicit application
(`DifferentialForm.toBilinear omega x`, …); the local hypothesis `hω` is renamed `homega`.
The production module itself is NOT imported. -/

section P3bMetricCopy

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

-- (P3b copy of l.42–48)
private def twoFormCurry :
    (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (E [×1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin 2 => E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

-- (P3b copy of l.50–55)
private theorem twoFormCurry_apply
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) : twoFormCurry a v w = a ![v, w] := by
  change a (Fin.cons v (fun _ : Fin 1 => w)) = a ![v, w]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- (P3b copy of l.57–60) The continuous bilinear map underlying a genuine smooth two-form. -/
private def DifferentialForm.toBilinear (omega : DifferentialForm I M 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  twoFormCurry (omega x)

/-- (P3b copy of l.62–66) Currying a two-form preserves its ordered evaluation. -/
private theorem DifferentialForm.toBilinear_apply (omega : DifferentialForm I M 2)
    (x : M) (v w : TangentSpace I x) :
    DifferentialForm.toBilinear omega x v w = omega x ![v, w] :=
  twoFormCurry_apply _ _ _

/-- (P3b copy of l.68–88) The two-form's bilinear section is smooth in the actual tangent
bundle. -/
private theorem DifferentialForm.contMDiff_toBilinear (omega : DifferentialForm I M 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (DifferentialForm.toBilinear omega x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have homega := (contMDiffAt_section x₀).mp (omega.contMDiff_toFun x₀)
  let L := twoFormCurry (E := E)
  have hL := L.contMDiffAt.comp x₀ homega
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

/-- (P3b copy of l.90–95) Twisting the second argument of a two-form by a smooth tangent
endomorphism. -/
private def DifferentialForm.twistedBilinear (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((DifferentialForm.toBilinear omega x).flip.comp (J x)).flip

/-- (P3b copy of l.97–103) Evaluation of the twisted bilinear field. -/
private theorem DifferentialForm.twistedBilinear_apply (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    DifferentialForm.twistedBilinear omega J x v w = omega x ![v, J x w] := by
  exact DifferentialForm.toBilinear_apply omega x v (J x w)

/-- (P3b copy of l.105–135) Smoothness of the twisted field follows from genuine bundle
composition. -/
private theorem DifferentialForm.contMDiff_twistedBilinear (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (DifferentialForm.twistedBilinear omega J x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have homega :=
    (contMDiffAt_section x₀).mp (DifferentialForm.contMDiff_toBilinear omega x₀)
  have hJ := (contMDiffAt_section x₀).mp (J.contMDiff_toFun x₀)
  let flip : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h := flip.contMDiffAt.comp x₀ ((flip.contMDiffAt.comp x₀ homega).clm_comp hJ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  ext v w
  dsimp only [Function.comp_apply]
  rw [BilinearForm.trivializationAt_apply x₀ hx]
  change DifferentialForm.toBilinear omega x
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
      (J x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w)) =
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
      ⟨x, DifferentialForm.toBilinear omega x⟩).2 v
        (((trivializationAt (E →L[ℝ] E)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y) x₀) ⟨x, J x⟩).2 w)
  rw [BilinearForm.trivializationAt_apply x₀ hx,
    hom_trivializationAt_apply (RingHom.id ℝ)]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_continuousLinearMapAt _ hx]

/-- (P3b copy of l.137–147) Alternation gives skew symmetry of the associated bilinear
form. -/
private theorem DifferentialForm.toBilinear_skew (omega : DifferentialForm I M 2)
    (x : M) (v w : TangentSpace I x) :
    DifferentialForm.toBilinear omega x v w = -DifferentialForm.toBilinear omega x w v := by
  have hdiag (u : TangentSpace I x) : DifferentialForm.toBilinear omega x u u = 0 := by
    rw [DifferentialForm.toBilinear_apply]
    exact (omega x).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have h := hdiag (v + w)
  simp only [map_add, _root_.add_apply] at h
  rw [hdiag v, hdiag w] at h
  linarith

/-- (P3b copy of l.149–165) A real (1,1)-form gives a symmetric form after twisting by its
complex structure. -/
private theorem DifferentialForm.twistedBilinear_symm (omega : DifferentialForm I M 2)
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v)
    (hinv : ∀ (x : M) (v w : TangentSpace I x),
      omega x ![J x v, J x w] = omega x ![v, w])
    (x : M) (v w : TangentSpace I x) :
    DifferentialForm.twistedBilinear omega J x v w =
      DifferentialForm.twistedBilinear omega J x w v := by
  change DifferentialForm.toBilinear omega x v (J x w) =
    DifferentialForm.toBilinear omega x w (J x v)
  have h : DifferentialForm.toBilinear omega x (J x v) (J x (J x w)) =
      DifferentialForm.toBilinear omega x v (J x w) := by
    simpa only [DifferentialForm.toBilinear_apply] using hinv x v (J x w)
  calc
    DifferentialForm.toBilinear omega x v (J x w) =
        -DifferentialForm.toBilinear omega x (J x v) w := by
      simpa only [hJ x w, map_neg] using h.symm
    _ = DifferentialForm.toBilinear omega x w (J x v) :=
      (DifferentialForm.toBilinear_skew omega x w (J x v)).symm

variable [FiniteDimensional ℝ E]

/-- (P3b copy of l.169–188) Construct the actual metric of a smooth positive real (1,1)-form.
The unit-ball boundedness and bundle smoothness are proved, not supplied. -/
private def metricOfPositiveReal11Form
    (J : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (omega : DifferentialForm I M 2)
    (hJ : ∀ (x : M) (v : TangentSpace I x), J x (J x v) = -v)
    (hinv : ∀ (x : M) (v w : TangentSpace I x),
      omega x ![J x v, J x w] = omega x ![v, w])
    (hpos : ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < omega x ![v, J x v]) : SmoothRiemannianMetric I M where
  inner := DifferentialForm.twistedBilinear omega J
  symm := DifferentialForm.twistedBilinear_symm omega J hJ hinv
  pos x v hv := by
    simpa only [DifferentialForm.twistedBilinear_apply] using hpos x v hv
  isVonNBounded x := Geometry.posDef_isVonNBounded (E := TangentSpace I x)
    (DifferentialForm.twistedBilinear omega J x)
    (by
      intro v hv
      exact lt_of_lt_of_eq (hpos x v hv)
        (DifferentialForm.twistedBilinear_apply omega J x v v).symm)
  contMDiff := DifferentialForm.contMDiff_twistedBilinear omega J

end DifferentialGeometry

end P3bMetricCopy

/-! ## §0b (P3b) Private faithful copy: the concrete standard two-form of the model

Source: `RicciFlow/Analysis/Complex/PositiveReal11VolumeDensity.lean` at fixed HEAD 2eb2095a
(sha256 4225f82a6ee851d93ac671a1ff0d92dad9e788cfd7bb1869b25ca08d973a3d48): context
l.20–24, `realPlaneArea` l.60–62, `complexCoordinateMap` l.64–68, `standardComplexTwoForm`
l.70–72, `standardComplexTwoForm_apply` l.74–84, `_invariant` l.86–94, `_positive` l.96–110,
`_first_plane` l.154–157. Every declaration is `private`; otherwise verbatim. The production
module itself is NOT imported. -/

section P3bVolumeCopy

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.AnalyticMMP

/-- (P3b copy of l.60–62) The determinant area form on the real coordinate plane. -/
private def realPlaneArea : (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating with cont := continuous_id.matrix_det }

/-- (P3b copy of l.64–68) Real and imaginary parts of one actual complex coordinate. -/
private def complexCoordinateMap (n : ℕ) (i : Fin n) : (Fin n → ℂ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun k => if k = 0 then
    Complex.reCLM.comp (ContinuousLinearMap.proj i) else
    Complex.imCLM.comp (ContinuousLinearMap.proj i)

/-- (P3b copy of l.70–72) The concrete standard positive two-form, as the sum of coordinate
area forms. -/
private def standardComplexTwoForm (n : ℕ) : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin n, realPlaneArea.compContinuousLinearMap (complexCoordinateMap n i)

/-- (P3b copy of l.74–84) Coordinate evaluation of the concrete reference two-form. -/
private theorem standardComplexTwoForm_apply (n : ℕ) (v w : Fin n → ℂ) :
    standardComplexTwoForm n ![v, w] =
      ∑ i : Fin n, ((v i).re * (w i).im - (v i).im * (w i).re) := by
  simp only [standardComplexTwoForm, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (Matrix.of (fun k l : Fin 2 => complexCoordinateMap n i (![v, w] k) l)).det = _
  rw [Matrix.det_fin_two]
  simp [complexCoordinateMap]

/-- (P3b copy of l.86–94) The reference two-form is invariant under the ordinary
multiplication by `i`. -/
private theorem standardComplexTwoForm_invariant (n : ℕ) (v w : Fin n → ℂ) :
    standardComplexTwoForm n ![Complex.I • v, Complex.I • w] =
      standardComplexTwoForm n ![v, w] := by
  rw [standardComplexTwoForm_apply, standardComplexTwoForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- (P3b copy of l.96–110) The standard reference has strictly positive value on every
nonzero complex line. -/
private theorem standardComplexTwoForm_positive (n : ℕ) (v : Fin n → ℂ) (hv : v ≠ 0) :
    0 < standardComplexTwoForm n ![v, Complex.I • v] := by
  rw [standardComplexTwoForm_apply]
  have he : (∑ i : Fin n, ((v i).re * (Complex.I • v i).im -
      (v i).im * (Complex.I • v i).re)) = ∑ i : Fin n, Complex.normSq (v i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  change 0 < ∑ i : Fin n, ((v i).re * (Complex.I • v i).im -
    (v i).im * (Complex.I • v i).re)
  rw [he]
  apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- (P3b copy of l.154–157) The reference area on the first complex line is exactly one. -/
private theorem standardComplexTwoForm_first_plane (n : ℕ) :
    standardComplexTwoForm (n + 1) ![Pi.single 0 (1 : ℂ), Pi.single 0 Complex.I] = 1 := by
  simp [standardComplexTwoForm_apply, Fin.sum_univ_succ]

end DifferentialGeometry.AnalyticMMP

end P3bVolumeCopy

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent.ConsumerProofs

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open ComplexManifold.PotentialCurrent.Consumers
-- (P3b) The whole namespace (it contains only the private copies of §0b).
open DifferentialGeometry.AnalyticMMP

universe uE uM

-- (P3b) Only the binders every lemma uses (`unusedSectionVars`), as in the parent's P002
-- repairs; the Borel and finiteness hypotheses are added where they are used (§1′).
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- The Borel σ-algebra of the ORIGINAL topology.
-- (A05 correction) `private`, as in production, so the linters do not see auto-named local
-- instances (`defsWithUnderscore`, `docBlame`, `docBlameThm`).
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-! ## §1 Generic lemmas on an original complex manifold -/

section Generic

/-- The zero 2-form is a closed real (1,1)-form. -/
theorem isClosedReal11_zero : IsClosedReal11 (0 : Form E M 2) :=
  ⟨PositivityStokes.form_exteriorDerivative_zero, fun _ _ _ => rfl⟩

/-- Wedging on the left preserves test forms. -/
theorem isTestForm_wedge_of_right {k l : ℕ} (θ : Form E M k) {η : Form E M l}
    (hη : IsTestForm η) : IsTestForm (wedge θ η) := by
  obtain ⟨K, hK, hηK⟩ := hη
  exact ⟨K, hK, PositivityStokes.vanishesOff_wedge_right θ hηK⟩

/-- A smooth compactly supported function is a test `0`-form. -/
theorem isTestForm_ofFunction {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport f) :
    IsTestForm (DifferentialGeometry.DifferentialForm.ofFunction f hf) := by
  refine ⟨tsupport f, hc, fun x hx => ?_⟩
  have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  change (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) (f x) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) = 0
  rw [h0]
  ext v
  rfl

/-- The constant function one, cast to degree `2 (1 - 1)`, is strongly positive (it is the
generator `wedgePow 0 = 1` of the cone). -/
theorem isStronglyPositive_castForm_oneForm (hmp : 0 = 2 * (1 - 1)) :
    IsStronglyPositive (castForm hmp (oneForm E M)) := by
  intro x
  -- (P026) transport to the model `E` before `ext` (P025 l.436: no `Module` instance on the
  -- bundle fibre)
  let Jx : E →L[ℝ] E := J x
  let F : E [⋀^Fin (2 * (1 - 1))]→L[ℝ] ℝ := castForm hmp (oneForm E M) x
  have hx : F = wedgePow (1 - 1) (fun i => elementaryPositive Jx (Fin.elim0 i)) := by
    ext v
    rfl
  have hF : F ∈ stronglyPositiveCone Jx (1 - 1) := by
    rw [hx]
    exact subset_closure (PointedCone.subset_hull ⟨fun i => Fin.elim0 i, rfl⟩)
  exact hF

/-- A sequence of real multiples `cⱼ • θ` with `cⱼ → 1` converges to `θ` in the
C^∞-on-compacts topology of forms (FC4). -/
theorem smoothlyTendsto_smul {k : ℕ} (θ : Form E M k) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1)) : SmoothlyTendsto (fun j => c j • θ) θ := by
  unfold SmoothlyTendsto formSmoothTopology
  rw [nhds_iInf, tendsto_iInf]
  intro e
  rw [nhds_iInf, tendsto_iInf]
  intro jd
  rw [nhds_induced, tendsto_comap_iff, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro S hS
  have hU : UniqueDiffOn ℝ e.val.target := e.val.open_target.uniqueDiffOn
  have hcd : ContDiffOn ℝ ∞ (chartPullback e.val θ) e.val.target :=
    DifferentialGeometry.DifferentialForm.contDiffOn_chartPullback e.val
      (contMDiffOn_symm_of_mem_maximalAtlas e.prop) θ
  have hsmul : ∀ (a : ℝ) (z : E), z ∈ e.val.target →
      iteratedFDerivWithin ℝ jd (chartPullback e.val (a • θ)) e.val.target z =
        a • iteratedFDerivWithin ℝ jd (chartPullback e.val θ) e.val.target z := by
    intro a z hz
    have hpb : chartPullback e.val (a • θ) = a • chartPullback e.val θ := by
      funext y
      ext v
      rfl
    rw [hpb]
    exact iteratedFDerivWithin_const_smul_apply ((hcd z hz).of_le (mod_cast le_top)) hU hz
  have hGc : Continuous fun z : e.val.target =>
      iteratedFDerivWithin ℝ jd (chartPullback e.val θ) e.val.target (z : E) :=
    (hcd.continuousOn_iteratedFDerivWithin (mod_cast le_top) hU).comp_continuous
      continuous_subtype_val fun z => z.2
  obtain ⟨C, hC⟩ := (hS : IsCompact S).exists_bound_of_continuousOn hGc.continuousOn
  have hC0 : 0 < max C 0 + 1 := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ j in atTop, dist (c j) 1 < ε / (max C 0 + 1) :=
    Metric.tendsto_nhds.mp hc _ (div_pos hε hC0)
  filter_upwards [hev] with j hj z hz
  simp only [Function.comp_apply, UniformOnFun.toFun_ofFun]
  rw [hsmul (c j) z z.2, dist_eq_norm]
  set X := iteratedFDerivWithin ℝ jd (chartPullback e.val θ) e.val.target (z : E) with hX
  have hXC : ‖X‖ ≤ max C 0 := (hC z hz).trans (le_max_left _ _)
  rw [Real.dist_eq, lt_div_iff₀ hC0] at hj
  calc ‖X - c j • X‖ = |c j - 1| * ‖X‖ := by
        rw [show X - c j • X = (1 - c j) • X by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_sub_comm]
    _ ≤ |c j - 1| * (max C 0 + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ < ε := hj

end Generic

/-! ## §1′ Generic lemmas on the current -/

section GenericCurrent

-- (P3b) Every lemma of this section uses the Borel structure of `E` (`topIntegral`); the
-- finiteness and topology hypotheses are explicit binders of the two lemmas that use them.
variable [MeasurableSpace E] [BorelSpace E] (hJ : JPullbackSmoothStatement (E := E) (M := M))
  {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)

/-- At the zero background, negating the potential negates the current. -/
theorem currentValue_zero_neg (φ : M → ℝ) (η : Form E M m) :
    currentValue hJ b hm 0 (fun x => -φ x) η = -currentValue hJ b hm 0 φ η := by
  -- (P3b) the weight `-φ = (-1) * φ` factors out (parent `weightedTopIntegral_const_mul`, no
  -- hypotheses); the parent's `weightedTopIntegral_neg` negates the FORM, not the weight
  have hw : weightedTopIntegral b (fun x => -φ x) (castForm hm (formDdc hJ η)) =
      -weightedTopIntegral b φ (castForm hm (formDdc hJ η)) := by
    have h := weightedTopIntegral_const_mul b φ (-1) (castForm hm (formDdc hJ η))
    simp only [neg_one_mul] at h
    exact h
  unfold currentValue
  rw [PositivityStokes.form_zero_wedge, castForm_zero, ComplexManifold.topIntegral_zero, hw,
    zero_add, zero_add]

/-- Linearity in the background (no hypothesis): the defect of `a • θ`. -/
theorem currentValue_smul_sub (a : ℝ) (θ : Form E M 2) (φ : M → ℝ) (η : Form E M m) :
    currentValue hJ b hm (a • θ) φ η - currentValue hJ b hm θ φ η =
      (a - 1) * ComplexManifold.topIntegral b (castForm (by omega) (wedge θ η)) := by
  unfold currentValue
  rw [DifferentialGeometry.DifferentialForm.smul_wedge, castForm_smul,
    ComplexManifold.topIntegral_smul]
  ring

/-- Smooth agreement, read off the family's Output 1 (linearity) and Output 2 (c). -/
theorem currentValue_eq_smooth_of_outputs [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] (h1 : Output1 hJ b hm) (h2 : Output2 hJ b hm)
    (hb : ComplexManifold.IsComplexOriented b) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {θ : Form E M 2} (hθ : IsClosedReal11 θ) {φ : M → ℝ}
    (hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) {η : Form E M m} (hη : IsTestForm η) :
    currentValue hJ b hm θ φ η =
      ComplexManifold.topIntegral b
        (castForm (by omega) (wedge (θ + manifoldDdc (J (E := E) (M := M)) φ hφs) η)) := by
  have hφ := PositivityStokes.isPhysicalL1Loc_of_contMDiff g hφs
  exact (h2 g θ φ hθ hφ (h1 g θ φ hθ hφ).1 hb).2.2.2.1 hφs η hη

/-- For a constant potential the current is the smooth pairing with the background. -/
theorem currentValue_const_of_outputs [FiniteDimensional ℂ E] [T2Space M]
    [SecondCountableTopology M] (h1 : Output1 hJ b hm) (h2 : Output2 hJ b hm)
    (hb : ComplexManifold.IsComplexOriented b) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {θ : Form E M 2} (hθ : IsClosedReal11 θ) (c : ℝ) {η : Form E M m} (hη : IsTestForm η) :
    currentValue hJ b hm θ (fun _ => c) η =
      ComplexManifold.topIntegral b (castForm (by omega) (wedge θ η)) := by
  rw [currentValue_eq_smooth_of_outputs hJ b hm h1 h2 hb g hθ
      (contMDiff_const : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun _ : M => c) hη,
    DifferentialGeometry.ComplexDifferential.manifoldDdc_const, add_zero]

end GenericCurrent

/-! ## §2 Linear algebra -/

section LinearAlgebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Right multiplication by a scalar `0`-form. -/
theorem wedgeProduct_smul_one {k : ℕ} (g : V [⋀^Fin k]→L[ℝ] ℝ) (c : ℝ) :
    ContinuousAlternatingMap.wedgeProduct g
        (c • ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1 : V [⋀^Fin 0]→L[ℝ] ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) = c • g := by
  rw [ContinuousAlternatingMap.wedge_smul, ContinuousAlternatingMap.wedgeProduct_scalar_unit]

/-- The FC9 wedge power of a constant family is the production repeated wedge power
(even degree: graded commutativity without sign). -/
theorem wedgePow_const_eq (a : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ p : ℕ, wedgePow p (fun _ => a) = ContinuousAlternatingMap.twoFormWedgePower a p
  | 0 => rfl
  | p + 1 => by
    rw [PositiveCone.wedgePow_succ, wedgePow_const_eq a p]
    ext v
    rw [ContinuousAlternatingMap.twoFormWedgePower, ContinuousAlternatingMap.domDomCongr_apply,
      ContinuousAlternatingMap.domDomCongr_apply,
      ContinuousAlternatingMap.wedge_antisymm a (ContinuousAlternatingMap.twoFormWedgePower a p),
      ContinuousAlternatingMap.domDomCongr_apply, ContinuousAlternatingMap.smul_apply]
    have hs : (-1 : ℝ) ^ (2 * (2 * p)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hs, one_smul]
    congr 1

/-- The standard form is nonnegative on every complex line. -/
theorem standardComplexTwoForm_nonneg (n : ℕ) (v : Fin n → ℂ) :
    0 ≤ standardComplexTwoForm n ![v, Complex.I • v] := by
  rw [DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]

/-- The first coordinate plane has area one. -/
theorem stdFirstPlane :
    standardComplexTwoForm 1 ![Pi.single 0 (1 : ℂ), Pi.single 0 Complex.I] = 1 :=
  DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_first_plane 0

end LinearAlgebra

/-! ## §3 The model `Cn k`: smoothness of ‖z‖², ddᶜ‖z‖², metric, bumps -/

section Model

/-- The real part of the `i`-th complex coordinate. -/
def reCoord (k : ℕ) (i : Fin k) : Cn k →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

/-- The imaginary part of the `i`-th complex coordinate. -/
def imCoord (k : ℕ) (i : Fin k) : Cn k →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj i)

/-- The real coordinate functional evaluates to the real part of the coordinate. -/
@[simp] theorem reCoord_apply (k : ℕ) (i : Fin k) (z : Cn k) : reCoord k i z = (z i).re := rfl

/-- The imaginary coordinate functional evaluates to the imaginary part of the coordinate. -/
@[simp] theorem imCoord_apply (k : ℕ) (i : Fin k) (z : Cn k) : imCoord k i z = (z i).im := rfl

/-- `‖z‖²` as the sum of squares of the real coordinate functionals. -/
theorem quad_eq_coords (k : ℕ) :
    quad k = fun z => ∑ i, (reCoord k i z * reCoord k i z + imCoord k i z * imCoord k i z) := by
  funext z
  simp only [quad, Complex.normSq_apply, reCoord_apply, imCoord_apply]

/-- `‖z‖²` is smooth on the model. -/
theorem quad_contDiff (k : ℕ) : ContDiff ℝ ∞ (quad k) := by
  rw [quad_eq_coords]
  exact ContDiff.sum fun i _ =>
    ((reCoord k i).contDiff.mul (reCoord k i).contDiff).add
      ((imCoord k i).contDiff.mul (imCoord k i).contDiff)

/-- PRODUCED witness: `‖z‖²` is smooth. -/
theorem quadSmooth (k : ℕ) : QuadSmoothStatement k :=
  contMDiff_iff_contDiff.mpr (quad_contDiff k)

/-- The derivative of `‖z‖²` at `y` in the direction `u` is `2 Re⟨y, u⟩`. -/
theorem fderiv_quad_apply (k : ℕ) (y u : Cn k) :
    fderiv ℝ (quad k) y u = ∑ i, 2 * ((y i).re * (u i).re + (y i).im * (u i).im) := by
  have hD : HasFDerivAt (fun z : Cn k => ∑ i, (reCoord k i z * reCoord k i z +
      imCoord k i z * imCoord k i z))
      (∑ i, ((reCoord k i y • reCoord k i + reCoord k i y • reCoord k i) +
        (imCoord k i y • imCoord k i + imCoord k i y • imCoord k i))) y :=
    HasFDerivAt.fun_sum fun i _ =>
      ((reCoord k i).hasFDerivAt.fun_mul (reCoord k i).hasFDerivAt).fun_add
        ((imCoord k i).hasFDerivAt.fun_mul (imCoord k i).hasFDerivAt)
  -- (P3b) `ContinuousLinearMap.{sum,add,smul}_apply` are deprecated aliases of these
  rw [quad_eq_coords, hD.fderiv, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, reCoord_apply, imCoord_apply]
  ring

/-- O3 on the model: the canonical structure is multiplication by `i`. (P3b) From the parent's
`canonicalJ_isComplexI` (frozen parent L1, `…CanonicalPotentialCurrent.JPullback`), replacing
the production `MixedTrace.canonicalJ_apply` of the removed `ComplexMixedTraceVolume`. -/
theorem J_model_apply (k : ℕ) (y v : Cn k) :
    (J (E := Cn k) (M := Cn k)) y v = Complex.I • v :=
  canonicalJ_isComplexI (E := Cn k) (M := Cn k) y v

/-- `dᶜ‖z‖²(y)(v) = Σᵢ (Re yᵢ Im vᵢ - Im yᵢ Re vᵢ)`. -/
theorem manifoldDc_quad_apply (k : ℕ) (hq : QuadSmoothStatement k) (y v : Cn k) :
    (manifoldDc (J (E := Cn k) (M := Cn k)) (quad k) hq y : Cn k [⋀^Fin 1]→L[ℝ] ℝ) ![v] =
      standardComplexTwoForm k ![y, v] := by
  refine (DifferentialGeometry.ComplexDifferential.manifoldDc_apply_vec
    (J (E := Cn k) (M := Cn k)) hq y v).trans ?_
  rw [J_model_apply, mvfderiv_eq_fderiv]
  change -(fderiv ℝ (quad k) y (Complex.I • v)) / 2 = standardComplexTwoForm k ![y, v]
  rw [fderiv_quad_apply, DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_apply]
  have hterm : ∀ i, 2 * ((y i).re * ((Complex.I • v) i).re + (y i).im * ((Complex.I • v) i).im) =
      -2 * ((y i).re * (v i).im - (y i).im * (v i).re) := by
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  ring

/-- ddᶜ‖z‖² = 2 · (standard area form), at every point of the model. -/
theorem manifoldDdc_quad_two (k : ℕ) (hq : QuadSmoothStatement k) (x : Cn k) :
    (manifoldDdc (J (E := Cn k) (M := Cn k)) (quad k) hq x : Cn k [⋀^Fin 2]→L[ℝ] ℝ) =
      (2 : ℝ) • standardComplexTwoForm k := by
  have hfield : (fun y : Cn k =>
      (manifoldDc (J (E := Cn k) (M := Cn k)) (quad k) hq y : Cn k [⋀^Fin 1]→L[ℝ] ℝ)) =
      ⇑(ContinuousAlternatingMap.curryLeft (standardComplexTwoForm k)) := by
    funext y
    ext m
    have hm : m = ![m 0] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hm]
    -- (P3b) closed by terms (default transparency), not by `rw` across the fibre
    exact (manifoldDc_quad_apply k hq y (m 0)).trans
      (ContinuousAlternatingMap.curryLeft_apply_apply (standardComplexTwoForm k) y ![m 0]).symm
  have h1 := DifferentialGeometry.DifferentialForm.exteriorDerivative_modelSpace
    (manifoldDc (J (E := Cn k) (M := Cn k)) (quad k) hq) x
  have h3 : extDeriv (⇑(ContinuousAlternatingMap.curryLeft (standardComplexTwoForm k))) x =
      (1 + 1 : ℕ) • standardComplexTwoForm k := by
    unfold extDeriv
    rw [ContinuousLinearMap.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
  have h4 : ((1 + 1 : ℕ) • standardComplexTwoForm k : Cn k [⋀^Fin 2]→L[ℝ] ℝ) =
      (2 : ℝ) • standardComplexTwoForm k := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  exact ((h1.trans (congrArg (fun F => extDeriv F x) hfield)).trans h3).trans h4

/-- `ddᶜ‖z‖² ≠ 0` on `Cn 1`. -/
theorem manifoldDdc_quad_ne_zero (hq : QuadSmoothStatement 1) :
    manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq ≠ 0 := by
  intro h
  -- (P3b) the value at `0`, transported to the model (no `rw` across the fibre)
  let D : Cn 1 [⋀^Fin 2]→L[ℝ] ℝ := manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq 0
  have hD : D = (2 : ℝ) • standardComplexTwoForm 1 := manifoldDdc_quad_two 1 hq 0
  have hD0 : D = 0 :=
    (congrArg (fun α : Form (Cn 1) (Cn 1) 2 => α 0) h).trans
      (DifferentialGeometry.DifferentialForm.zero_apply (0 : Cn 1))
  have h1 : D ![Pi.single 0 (1 : ℂ), Pi.single 0 Complex.I] = 2 := by
    rw [hD, ContinuousAlternatingMap.smul_apply, smul_eq_mul, stdFirstPlane, mul_one]
  rw [hD0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h1
  norm_num at h1

/-- The standard Kähler form is the constant standard area form. -/
theorem stdKahler_apply (k : ℕ) (hq : QuadSmoothStatement k) (x : Cn k) :
    (stdKahler k hq x : Cn k [⋀^Fin 2]→L[ℝ] ℝ) = standardComplexTwoForm k := by
  -- (P3b) transport to the model before rewriting (P3 erratum)
  let D : Cn k [⋀^Fin 2]→L[ℝ] ℝ := manifoldDdc (J (E := Cn k) (M := Cn k)) (quad k) hq x
  have hD : D = (2 : ℝ) • standardComplexTwoForm k := manifoldDdc_quad_two k hq x
  change (1 / 2 : ℝ) • D = _
  rw [hD, smul_smul]
  norm_num

/-- `θ₀` is a closed real (1,1)-form. -/
theorem isClosedReal11_stdKahler (k : ℕ) (hq : QuadSmoothStatement k) :
    IsClosedReal11 (stdKahler k hq) := by
  refine ⟨?_, fun x v w => ?_⟩
  · unfold stdKahler
    have hd : exteriorDerivative (manifoldDdc (J (E := Cn k) (M := Cn k)) (quad k) hq) = 0 :=
      DifferentialGeometry.ComplexDifferential.exteriorDerivative_manifoldDdc _ hq
    rw [DifferentialGeometry.DifferentialForm.exteriorDerivative_smul, hd, smul_zero]
  · have h1 := stdKahler_apply k hq x
    have h3 := J_model_apply k x v
    have h4 := J_model_apply k x w
    have hS := DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_invariant k v w
    calc stdKahler k hq x ![J x v, J x w]
        = standardComplexTwoForm k ![J x v, J x w] :=
          congrArg (fun T : Cn k [⋀^Fin 2]→L[ℝ] ℝ => T ![J x v, J x w]) h1
      _ = standardComplexTwoForm k ![v, w] := by rw [h3, h4]; exact hS
      _ = stdKahler k hq x ![v, w] :=
          (congrArg (fun T : Cn k [⋀^Fin 2]→L[ℝ] ℝ => T ![v, w]) h1).symm

/-- `θ₀` is positive on every nonzero complex line. -/
theorem stdKahler_positive (k : ℕ) (hq : QuadSmoothStatement k) :
    ∀ x (v : TangentSpace 𝓘(ℝ, Cn k) x), v ≠ 0 →
      0 < stdKahler k hq x ![v, (J (E := Cn k) (M := Cn k)) x v] := by
  intro x v hv
  have h1 := stdKahler_apply k hq x
  have h3 := J_model_apply k x v
  have hpos := DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_positive k v hv
  have h2 : 0 < standardComplexTwoForm k ![v, (J (E := Cn k) (M := Cn k)) x v] := by
    rw [h3]
    exact hpos
  exact lt_of_lt_of_eq h2
    (congrArg (fun T : Cn k [⋀^Fin 2]→L[ℝ] ℝ => T ![v, (J (E := Cn k) (M := Cn k)) x v]) h1).symm

/-- The flat Kähler metric of the model, built from `θ₀` by the private faithful copy (§0a) of
the production `metricOfPositiveReal11Form`. -/
def modelMetric (k : ℕ) (hq : QuadSmoothStatement k) :
    SmoothRiemannianMetric 𝓘(ℝ, Cn k) (Cn k) :=
  DifferentialGeometry.metricOfPositiveReal11Form (J (E := Cn k) (M := Cn k)) (stdKahler k hq)
    (fun x v => ComplexManifold.canonicalRealTangentJ_sq x v)
    (isClosedReal11_stdKahler k hq).2 (stdKahler_positive k hq)

/-- The standard real basis is complex oriented. -/
theorem isComplexOriented_stdRealBasis (k : ℕ) :
    ComplexManifold.IsComplexOriented (stdRealBasis k) :=
  ComplexManifold.isComplexOriented_complexRealBasis _

/-- On the model, the integral of a compactly supported top form is the integral of its
value on the basis against the Haar measure of the basis (identity chart). -/
theorem topIntegral_model {k N : ℕ} (b : Module.Basis (Fin N) ℝ (Cn k))
    (τ : Form (Cn k) (Cn k) N) (hτ : IsTestForm τ) :
    ComplexManifold.topIntegral b τ = ∫ z, τ z (fun i => b i) ∂b.addHaar := by
  obtain ⟨K, hK, hτK⟩ := hτ
  have hc : OpenPartialHomeomorph.refl (Cn k) ∈ IsManifold.maximalAtlas 𝓘(ℂ, Cn k) ∞ (Cn k) := by
    have h := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Cn k)) (n := ∞) (0 : Cn k)
    rwa [chartAt_self_eq] at h
  rw [ComplexManifold.topIntegral_eq_chartTopIntegral hc b τ hK
    (by rw [OpenPartialHomeomorph.refl_source]; exact subset_univ K) hτK]
  unfold DifferentialGeometry.DifferentialForm.chartTopIntegral
  rw [OpenPartialHomeomorph.refl_target, Measure.restrict_univ]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    DifferentialGeometry.DifferentialForm.chartTopCoefficient_refl b τ z)

/-- A `0`-form at a point is its function value times the scalar unit. -/
theorem zeroForm_eq_smul_one {k : ℕ} (η : Form (Cn k) (Cn k) 0) (z : Cn k) :
    @Eq (Cn k [⋀^Fin 0]→L[ℝ] ℝ) (η z)
      (DifferentialGeometry.DifferentialForm.toFunction η z •
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn k) (Fin 0) 1) := by
  -- (P3b) transport to the model before rewriting (P3 erratum)
  let ηz : Cn k [⋀^Fin 0]→L[ℝ] ℝ := η z
  change ηz = DifferentialGeometry.DifferentialForm.toFunction η z •
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn k) (Fin 0) 1
  ext v
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.constOfIsEmpty_apply,
    smul_eq_mul, mul_one]
  exact congrArg (⇑ηz) (Subsingleton.elim v 0)

/-- The standard real basis of `Cn 1`, in the order of the top-degree cast. -/
theorem stdRealBasis_one_comp (e : 2 + 0 = 1 * 2) :
    ((fun i => stdRealBasis 1 i) ∘ ⇑(finCongr e)) =
      ![Pi.single 0 (1 : ℂ), Pi.single 0 Complex.I] := by
  have h0 : finCongr e 0 = finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)) := Fin.ext rfl
  have h1 : finCongr e 1 = finProdFinEquiv ((0 : Fin 1), (1 : Fin 2)) := Fin.ext rfl
  funext i
  fin_cases i
  · change stdRealBasis 1 (finCongr e 0) = Pi.single 0 1
    rw [h0, stdRealBasis, ComplexManifold.complexRealBasis_apply, Pi.basisFun_apply,
      Complex.coe_basisOneI]
    simp
  · change stdRealBasis 1 (finCongr e 1) = Pi.single 0 Complex.I
    rw [h1, stdRealBasis, ComplexManifold.complexRealBasis_apply, Pi.basisFun_apply,
      Complex.coe_basisOneI]
    ext j
    rw [Subsingleton.elim j 0]
    simp

/-- The Haar measure of the standard real basis of `Cn 1` is the volume. -/
theorem addHaar_stdRealBasis_one : (stdRealBasis 1).addHaar = (volume : Measure (Cn 1)) := by
  let L : ℂ ≃L[ℝ] Cn 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
  have hb : stdRealBasis 1 =
      (Complex.basisOneI.map L.toLinearEquiv).reindex (finCongr (by norm_num : 2 = 1 * 2)) := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    obtain ⟨⟨j, ε⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hε : (finCongr (by norm_num : 2 = 1 * 2)).symm (finProdFinEquiv ((0 : Fin 1), ε)) = ε := by
      fin_cases ε <;> rfl
    rw [Module.Basis.reindex_apply, hε, Module.Basis.map_apply, stdRealBasis,
      ComplexManifold.complexRealBasis_apply, Pi.basisFun_apply]
    funext j'
    obtain rfl : j' = 0 := Subsingleton.elim j' 0
    simp [L]
  have hC : (Complex.basisOneI).addHaar = (volume : Measure ℂ) := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.addHaar_eq_volume
  have hLe : ⇑L = ⇑(MeasurableEquiv.funUnique (Fin 1) ℂ).symm := by
    funext z
    ext i
    simp [L]
  have hL : Measure.map (⇑L) (volume : Measure ℂ) = volume := by
    rw [hLe]
    exact ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ).symm _).map_eq
  rw [hb, Module.Basis.addHaar_reindex, ← Module.Basis.map_addHaar, hC, hL]

/-- The default bump at the origin of the model (radii `1 < 2`). -/
def modelBump (n : ℕ) : ContDiffBump (0 : Cn n) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The model bump function is smooth. -/
theorem modelBump_smooth (n : ℕ) : ContMDiff 𝓘(ℝ, Cn n) 𝓘(ℝ, ℝ) ∞ (modelBump n) :=
  contMDiff_iff_contDiff.mpr (modelBump n).contDiff

/-- The bump as a test `0`-form (PRODUCED witness of C3; factor of the C2/C4 witness). -/
def bumpForm (n : ℕ) : Form (Cn n) (Cn n) 0 :=
  DifferentialGeometry.DifferentialForm.ofFunction (modelBump n) (modelBump_smooth n)

/-- The model bump is a test `0`-form. -/
theorem isTestForm_bumpForm (n : ℕ) : IsTestForm (bumpForm n) :=
  isTestForm_ofFunction (modelBump_smooth n) (modelBump n).hasCompactSupport

/-- The function underlying the bump `0`-form is the bump. -/
theorem toFunction_bumpForm (n : ℕ) :
    DifferentialGeometry.DifferentialForm.toFunction (bumpForm n) = modelBump n :=
  DifferentialGeometry.DifferentialForm.toFunction_ofFunction _ _

/-- The PRODUCED nonzero test form of C2/C4: `θ₀^k ∧ ρ` (degree `2k + 0 = 2k`). -/
def bumpPower (k : ℕ) (hq : QuadSmoothStatement (k + 1)) :
    Form (Cn (k + 1)) (Cn (k + 1)) (2 * k) :=
  wedge (formWedgePow (stdKahler (k + 1) hq) k) (bumpForm (k + 1))

/-- `θ₀^k ∧ ρ` is a test form. -/
theorem isTestForm_bumpPower (k : ℕ) (hq : QuadSmoothStatement (k + 1)) :
    IsTestForm (bumpPower k hq) :=
  isTestForm_wedge_of_right _ (isTestForm_bumpForm (k + 1))

/-- Pointwise, `θ₀^k ∧ ρ` is the bump value times the `k`-th wedge power of the standard form. -/
theorem bumpPower_apply (k : ℕ) (hq : QuadSmoothStatement (k + 1)) (z : Cn (k + 1)) :
    @Eq (Cn (k + 1) [⋀^Fin (2 * k)]→L[ℝ] ℝ) (bumpPower k hq z)
      (modelBump (k + 1) z • wedgePow k (fun _ => standardComplexTwoForm (k + 1))) := by
  -- (P3b) transport the values at `z` to the model before rewriting (P3 erratum)
  let H : Cn (k + 1) [⋀^Fin (2 * k)]→L[ℝ] ℝ := formWedgePow (stdKahler (k + 1) hq) k z
  let F0 : Cn (k + 1) [⋀^Fin 0]→L[ℝ] ℝ := bumpForm (k + 1) z
  have hH : H = wedgePow k (fun _ => standardComplexTwoForm (k + 1)) :=
    (PositiveCone.formWedgePow_apply (stdKahler (k + 1) hq) z k).trans
      (congrArg (wedgePow (V := Cn (k + 1)) k) (funext fun _ => stdKahler_apply (k + 1) hq z))
  have hf : F0 = modelBump (k + 1) z •
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn (k + 1)) (Fin 0) 1 :=
    (zeroForm_eq_smul_one (bumpForm (k + 1)) z).trans (by rw [toFunction_bumpForm])
  change ContinuousAlternatingMap.wedgeProduct H F0 (ContinuousLinearMap.mul ℝ ℝ) = _
  rw [hH, hf, wedgeProduct_smul_one]

/-- The constant `θ₀ ∧ θ₀^k` evaluated on the standard basis is nonzero. -/
theorem wedge_std_value_ne_zero (k : ℕ) (e : 2 + 2 * k = (k + 1) * 2) :
    ContinuousAlternatingMap.wedgeProduct (standardComplexTwoForm (k + 1))
      (wedgePow k (fun _ => standardComplexTwoForm (k + 1))) (ContinuousLinearMap.mul ℝ ℝ)
      ((fun i => stdRealBasis (k + 1) i) ∘ ⇑(finCongr e)) ≠ 0 := by
  have e₂ : 2 * (k + 1) = (k + 1) * 2 := by ring
  have hval : ContinuousAlternatingMap.wedgeProduct (standardComplexTwoForm (k + 1))
      (wedgePow k (fun _ => standardComplexTwoForm (k + 1))) (ContinuousLinearMap.mul ℝ ℝ)
      ((fun i => stdRealBasis (k + 1) i) ∘ ⇑(finCongr e)) =
      ContinuousAlternatingMap.twoFormWedgePower (standardComplexTwoForm (k + 1)) (k + 1)
        (⇑((stdRealBasis (k + 1)).reindex (finCongr e₂).symm)) := by
    rw [← wedgePow_const_eq, PositiveCone.wedgePow_succ,
      ContinuousAlternatingMap.domDomCongr_apply]
    congr 1
    funext i
    simp only [Function.comp_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
    exact congrArg (stdRealBasis (k + 1)) (Fin.ext rfl)
  rw [hval]
  -- (P3b) nonvanishing from the frozen provider `CompatibleTwoFormVolume`, with the model's
  -- real-linear multiplication by `i` (replacing the production `ordinaryComplexBasis` route)
  let Jc : Cn (k + 1) →L[ℝ] Cn (k + 1) := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hJc : ∀ v : Cn (k + 1), Jc v = Complex.I • v := fun v => by
    simp only [Jc, ContinuousLinearMap.lsmul_apply]
  have hne := ContinuousAlternatingMap.normalized_twoFormWedgePower_ne_zero (k + 1)
    (standardComplexTwoForm (k + 1)) Jc ((stdRealBasis (k + 1)).reindex (finCongr e₂).symm)
    (fun v => by simp only [hJc, smul_smul, Complex.I_mul_I, neg_one_smul])
    (fun v w => by
      simp only [hJc]
      exact DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_invariant (k + 1) v w)
    (fun v hv => by
      simp only [hJc]
      exact DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_positive (k + 1) v hv)
  exact fun h => hne (by rw [h, zero_div])

/-- The PRODUCED witness pairs nonzero with `θ₀`. -/
theorem topIntegral_stdKahler_wedge_bumpPower_ne_zero (k : ℕ)
    (hq : QuadSmoothStatement (k + 1)) (e : 2 + 2 * k = (k + 1) * 2) :
    ComplexManifold.topIntegral (stdRealBasis (k + 1))
      (castForm e (wedge (stdKahler (k + 1) hq) (bumpPower k hq))) ≠ 0 := by
  have hτ := isTestForm_castForm e
    (isTestForm_wedge_of_right (stdKahler (k + 1) hq) (isTestForm_bumpPower k hq))
  have hpt : ∀ z : Cn (k + 1),
      (castForm e (wedge (stdKahler (k + 1) hq) (bumpPower k hq)) z)
          (fun i => stdRealBasis (k + 1) i) =
        modelBump (k + 1) z * ContinuousAlternatingMap.wedgeProduct
          (standardComplexTwoForm (k + 1))
          (wedgePow k (fun _ => standardComplexTwoForm (k + 1))) (ContinuousLinearMap.mul ℝ ℝ)
          ((fun i => stdRealBasis (k + 1) i) ∘ ⇑(finCongr e)) := by
    intro z
    -- (P3b) transport the values at `z` to the model before rewriting (P3 erratum)
    let K0 : Cn (k + 1) [⋀^Fin 2]→L[ℝ] ℝ := stdKahler (k + 1) hq z
    let P0 : Cn (k + 1) [⋀^Fin (2 * k)]→L[ℝ] ℝ := bumpPower k hq z
    have hK0 : K0 = standardComplexTwoForm (k + 1) := stdKahler_apply (k + 1) hq z
    have hP0 : P0 = modelBump (k + 1) z • wedgePow k (fun _ => standardComplexTwoForm (k + 1)) :=
      bumpPower_apply k hq z
    change ContinuousAlternatingMap.wedgeProduct K0 P0 (ContinuousLinearMap.mul ℝ ℝ)
        ((fun i => stdRealBasis (k + 1) i) ∘ ⇑(finCongr e)) = _
    rw [hK0, hP0, ContinuousAlternatingMap.wedge_smul, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
  rw [topIntegral_model _ _ hτ, integral_congr_ae (Eventually.of_forall hpt), integral_mul_const]
  exact mul_ne_zero ((modelBump (k + 1)).integral_pos).ne' (wedge_std_value_ne_zero k e)

/-- C1's computation: `T_{0,‖z‖²}(η) = 2 ∫ η d(addHaar)` on `Cn 1`. -/
theorem currentValue_quad_one (hJ : JPullbackSmoothStatement (E := Cn 1) (M := Cn 1))
    (hm : 0 + 2 = 1 * 2) (h1 : Output1 hJ (stdRealBasis 1) hm)
    (h2 : Output2 hJ (stdRealBasis 1) hm) (hq : QuadSmoothStatement 1)
    (η : Form (Cn 1) (Cn 1) 0) (hη : IsTestForm η) :
    currentValue hJ (stdRealBasis 1) hm 0 (quad 1) η =
      2 * ∫ z, DifferentialGeometry.DifferentialForm.toFunction η z ∂(stdRealBasis 1).addHaar := by
  have hτ : IsTestForm (castForm (by norm_num : 2 + 0 = 1 * 2)
      (wedge (manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq) η)) :=
    isTestForm_castForm _ (isTestForm_wedge_of_right _ hη)
  have hpt : ∀ z : Cn 1,
      (castForm (by norm_num : 2 + 0 = 1 * 2)
        (wedge (manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq) η) z)
          (fun i => stdRealBasis 1 i) =
        2 * DifferentialGeometry.DifferentialForm.toFunction η z := by
    intro z
    -- (P3b) transport the values at `z` to the model before rewriting (P3 erratum)
    let D : Cn 1 [⋀^Fin 2]→L[ℝ] ℝ := manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq z
    let η0 : Cn 1 [⋀^Fin 0]→L[ℝ] ℝ := η z
    have hD : D = (2 : ℝ) • standardComplexTwoForm 1 := manifoldDdc_quad_two 1 hq z
    have hη0 : η0 = DifferentialGeometry.DifferentialForm.toFunction η z •
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Cn 1) (Fin 0) 1 :=
      zeroForm_eq_smul_one η z
    change ContinuousAlternatingMap.wedgeProduct D η0 (ContinuousLinearMap.mul ℝ ℝ)
        ((fun i => stdRealBasis 1 i) ∘ ⇑(finCongr (by norm_num : 2 + 0 = 1 * 2))) =
      2 * DifferentialGeometry.DifferentialForm.toFunction η z
    rw [hD, hη0, wedgeProduct_smul_one, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, stdRealBasis_one_comp,
      stdFirstPlane]
    ring
  calc currentValue hJ (stdRealBasis 1) hm 0 (quad 1) η
      = ComplexManifold.topIntegral (stdRealBasis 1) (castForm (by norm_num : 2 + 0 = 1 * 2)
          (wedge (0 + manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq) η)) :=
        currentValue_eq_smooth_of_outputs hJ _ hm h1 h2 (isComplexOriented_stdRealBasis 1)
          (modelMetric 1 hq) isClosedReal11_zero hq hη
    _ = ComplexManifold.topIntegral (stdRealBasis 1) (castForm (by norm_num : 2 + 0 = 1 * 2)
          (wedge (manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq) η)) := by
        rw [zero_add]
    _ = ∫ z, (castForm (by norm_num : 2 + 0 = 1 * 2)
          (wedge (manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq) η) z)
            (fun i => stdRealBasis 1 i) ∂(stdRealBasis 1).addHaar :=
        topIntegral_model _ _ hτ
    _ = ∫ z, 2 * DifferentialGeometry.DifferentialForm.toFunction η z
          ∂(stdRealBasis 1).addHaar :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = 2 * ∫ z, DifferentialGeometry.DifferentialForm.toFunction η z
          ∂(stdRealBasis 1).addHaar :=
        integral_const_mul _ _

/-- ddᶜ‖z‖² is a semipositive (1,1)-form on `Cn 1`. -/
theorem isSemipositive11_ddc_quad (hq : QuadSmoothStatement 1) :
    IsSemipositive11 (0 + manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq) := by
  rw [zero_add]
  refine ⟨fun x v w => ?_, fun x v => ?_⟩
  · have hD := manifoldDdc_quad_two 1 hq x
    have h3 := J_model_apply 1 x v
    have h4 := J_model_apply 1 x w
    have hS := DifferentialGeometry.AnalyticMMP.standardComplexTwoForm_invariant 1 v w
    calc manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq x
          ![(J (E := Cn 1) (M := Cn 1)) x v, (J (E := Cn 1) (M := Cn 1)) x w]
        = ((2 : ℝ) • standardComplexTwoForm 1)
            ![(J (E := Cn 1) (M := Cn 1)) x v, (J (E := Cn 1) (M := Cn 1)) x w] :=
          congrArg (fun T : Cn 1 [⋀^Fin 2]→L[ℝ] ℝ =>
            T ![(J (E := Cn 1) (M := Cn 1)) x v, (J (E := Cn 1) (M := Cn 1)) x w]) hD
      _ = ((2 : ℝ) • standardComplexTwoForm 1) ![v, w] := by
          rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, h3, h4,
            hS]
      _ = manifoldDdc (J (E := Cn 1) (M := Cn 1)) (quad 1) hq x ![v, w] :=
          (congrArg (fun T : Cn 1 [⋀^Fin 2]→L[ℝ] ℝ => T ![v, w]) hD).symm
  · have hD := manifoldDdc_quad_two 1 hq x
    have h3 := J_model_apply 1 x v
    have hnn := standardComplexTwoForm_nonneg 1 v
    have h2 : 0 ≤ ((2 : ℝ) • standardComplexTwoForm 1) ![v, (J (E := Cn 1) (M := Cn 1)) x v] := by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, h3]
      exact mul_nonneg zero_le_two hnn
    exact le_of_le_of_eq h2
      (congrArg (fun T : Cn 1 [⋀^Fin 2]→L[ℝ] ℝ =>
        T ![v, (J (E := Cn 1) (M := Cn 1)) x v]) hD).symm

end Model

/-! ## §4 The consumers, derived from the family -/

section Consumers

/-- C1, from `LocalFamilyAt` of `Cn 1` (Outputs 1 and 2 (c)). -/
theorem c1_of_family (hL : LocalFamilyAt (E := Cn 1) (M := Cn 1)) : C1SmoothNonzeroDdc := by
  obtain ⟨hJ, -, -, hOut⟩ := hL
  obtain ⟨h1, h2, -⟩ := hOut (stdRealBasis 1) (by norm_num : 0 + 2 = 1 * 2)
  refine ⟨quadSmooth 1, hJ, manifoldDdc_quad_ne_zero (quadSmooth 1), fun η hη => ?_⟩
  rw [currentValue_quad_one hJ _ h1 h2 (quadSmooth 1) η hη, addHaar_stdRealBasis_one]

/-- C2, from `LocalFamilyAt` of `Cn (k+1)` (Outputs 1 and 2 (c)). -/
theorem c2_of_family (hL : ∀ k : ℕ, LocalFamilyAt (E := Cn (k + 1)) (M := Cn (k + 1))) :
    C2ConstantPotential := by
  intro k c
  obtain ⟨hJ, -, -, hOut⟩ := hL k
  have hq := quadSmooth (k + 1)
  obtain ⟨h1, h2, -⟩ := hOut (stdRealBasis (k + 1)) (by ring : 2 * k + 2 = (k + 1) * 2)
  have hθ := isClosedReal11_stdKahler (k + 1) hq
  have hb := isComplexOriented_stdRealBasis (k + 1)
  have hconst : ∀ (a : ℝ) {η : Form (Cn (k + 1)) (Cn (k + 1)) (2 * k)}, IsTestForm η →
      currentValue hJ (stdRealBasis (k + 1)) (by ring) (stdKahler (k + 1) hq) (fun _ => a) η =
        ComplexManifold.topIntegral (stdRealBasis (k + 1))
          (castForm (by ring) (wedge (stdKahler (k + 1) hq) η)) :=
    fun a η hη => currentValue_const_of_outputs hJ _ _ h1 h2 hb (modelMetric (k + 1) hq) hθ a hη
  refine ⟨hq, hJ, fun η hη => (hconst c hη).trans (hconst 0 hη).symm, bumpPower k hq,
    isTestForm_bumpPower k hq, ?_⟩
  rw [hconst c (isTestForm_bumpPower k hq)]
  exact topIntegral_stdKahler_wedge_bumpPower_ne_zero k hq _

/-- C3, from `LocalFamilyAt` of `Cn 1` (Outputs 1 and 2 (c)). -/
theorem c3_of_family (hL : LocalFamilyAt (E := Cn 1) (M := Cn 1)) : C3QuadraticBumpSign := by
  obtain ⟨hJ, -, -, hOut⟩ := hL
  obtain ⟨h1, h2, -⟩ := hOut (stdRealBasis 1) (by norm_num : 0 + 2 = 1 * 2)
  have hq := quadSmooth 1
  have hpos : 0 < currentValue hJ (stdRealBasis 1) (by norm_num) 0 (quad 1) (bumpForm 1) := by
    rw [currentValue_quad_one hJ _ h1 h2 hq _ (isTestForm_bumpForm 1), toFunction_bumpForm]
    exact mul_pos two_pos (modelBump 1).integral_pos
  refine ⟨hq, hJ, isSemipositive11_ddc_quad hq, bumpForm 1, isTestForm_bumpForm 1,
    fun z => ?_, hpos, ?_, currentValue_zero_neg hJ _ _ _ _⟩
  · rw [toFunction_bumpForm]
    exact (modelBump 1).nonneg
  · rw [currentValue_zero_neg]
    exact neg_neg_of_pos hpos

/-- C4, with the family's J-pullback witness on `Cn (k+1)`; the convergence and the defect
identities are exact consequences of linearity in the background. -/
theorem c4_of_family (hL : ∀ k : ℕ, LocalFamilyAt (E := Cn (k + 1)) (M := Cn (k + 1))) :
    C4VaryingBackground := by
  intro k g φ _
  obtain ⟨hJ, -, -, -⟩ := hL k
  have hq := quadSmooth (k + 1)
  have hc : Tendsto (fun j : ℕ => 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hdefect : ∀ (η : Form (Cn (k + 1)) (Cn (k + 1)) (2 * k)) (j : ℕ),
      currentValue hJ (stdRealBasis (k + 1)) (by ring)
          ((1 + 1 / ((j : ℝ) + 1)) • stdKahler (k + 1) hq) φ η -
        currentValue hJ (stdRealBasis (k + 1)) (by ring) (stdKahler (k + 1) hq) φ η =
      (1 / ((j : ℝ) + 1)) * ComplexManifold.topIntegral (stdRealBasis (k + 1))
        (castForm (by ring) (wedge (stdKahler (k + 1) hq) η)) := by
    intro η j
    rw [currentValue_smul_sub]
    congr 1
    ring
  refine ⟨hq, hJ, smoothlyTendsto_smul _ hc, fun η _ => ?_, fun η _ j => hdefect η j,
    bumpPower k hq, isTestForm_bumpPower k hq,
    topIntegral_stdKahler_wedge_bumpPower_ne_zero k hq _, fun j => hdefect _ j⟩
  have hlim := (tendsto_const_nhds (x := currentValue hJ (stdRealBasis (k + 1)) (by ring)
      (stdKahler (k + 1) hq) φ η)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (ComplexManifold.topIntegral
      (stdRealBasis (k + 1)) (castForm (by ring : 2 + 2 * k = (k + 1) * 2)
        (wedge (stdKahler (k + 1) hq) η))))
  simp only [zero_mul, add_zero] at hlim
  refine hlim.congr fun j => ?_
  have h := hdefect η j
  linarith

/-- C5, from `LocalFamilyAt` of the given compact curve (Output 4 (i)); the pairing with `1`
uses the P2 lemmas `ddᶜ 1 = 0` and `θ ∧ 1 = θ`. -/
theorem c5_of_family (hL : LocalFamilyContract.{0, 0}) : C5DimensionOnePairing := by
  intro E _ _ _ _ _ M _ _ _ _ _ _ _
  obtain ⟨hJ, -, -, hOut⟩ := hL E M
  refine ⟨hJ, fun b hb g θ φ hθ hφ => ?_⟩
  have hpair : currentValue hJ b (by norm_num : 0 + 2 = 1 * 2) θ φ (oneForm E M) =
      ComplexManifold.topIntegral b (castForm (by norm_num : 2 = 1 * 2) θ) := by
    rw [PositivityStokes.currentValue_eq_topIntegral_of_formDdc_eq_zero hJ b
      (by norm_num : 0 + 2 = 1 * 2) (PositivityStokes.formDdc_oneForm hJ) θ φ]
    exact congrArg (fun τ : Form E M 2 => ComplexManifold.topIntegral b (castForm (by norm_num) τ))
      (PositivityStokes.wedge_oneForm θ)
  refine ⟨hpair, fun S hS => ?_⟩
  have h4 := ((hOut b (by norm_num : 0 + 2 = 1 * 2)).2.2.2.1 g θ φ hθ hφ hb).1 S hS
    (by norm_num : 0 = 2 * (1 - 1)) (oneForm E M)
    ⟨univ, isCompact_univ, PositivityStokes.vanishesOff_univ _⟩
    (isStronglyPositive_castForm_oneForm _)
  rw [hpair] at h4
  exact h4

/-- B0 (a): rank zero carries no degree-two current. -/
theorem b0DimensionZero : B0DimensionZero := by
  intro m h
  omega

/-- B0 (b): on an empty carrier, PRODUCE `hJ`; every current value is zero. -/
theorem b0EmptyCarrier : B0EmptyCarrier := by
  intro E _ _ _ _ _ M _ _ _ _ _ _
  have hJ : JPullbackSmoothStatement (E := E) (M := M) := by
    intro k α x
    exact isEmptyElim x
  refine ⟨hJ, fun {n m} b hm θ φ η => ?_⟩
  have hz : ∀ {k : ℕ} (α : Form E M k), α = 0 := fun α =>
    ContMDiffSection.ext fun x => isEmptyElim x
  have h1 : castForm (by omega : 2 + m = n * 2) (wedge θ η) = 0 := hz _
  have h2 : castForm hm (formDdc hJ η) = 0 := hz _
  unfold currentValue
  rw [h1, h2, ComplexManifold.topIntegral_zero, weightedTopIntegral_zero, add_zero]

/-- GENUINE derivation of every consumer from the family at universe level 0. -/
theorem familyAppliesToConsumers : FamilyAppliesToConsumers := by
  intro hF
  exact ⟨c1_of_family (hF.1 (Cn 1) (Cn 1)), c2_of_family fun k => hF.1 (Cn (k + 1)) (Cn (k + 1)),
    c3_of_family (hF.1 (Cn 1) (Cn 1)), c4_of_family fun k => hF.1 (Cn (k + 1)) (Cn (k + 1)),
    c5_of_family hF.1, b0DimensionZero, b0EmptyCarrier⟩

/-- All consumers outright, from a proof of the family at universe level 0. -/
theorem allConsumers_of_family (hF : FullFamilyContract.{0, 0}) : AllConsumers :=
  familyAppliesToConsumers hF

end Consumers

end ComplexManifold.PotentialCurrent.ConsumerProofs
