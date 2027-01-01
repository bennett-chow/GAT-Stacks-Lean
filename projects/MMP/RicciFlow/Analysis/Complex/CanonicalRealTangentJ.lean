/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! Canonical real tangent complex structure on an ordinary complex manifold. -/

open Manifold IsManifold
open scoped Manifold ContDiff

namespace CanonicalComplexTangentPreparation

noncomputable section

/-- The complete canonical-real-tangent-J property on the original charted space.
The actual complex-manifold assumption belongs to its constructor theorem. -/
def CanonicalRealTangentJContract
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  ∃ hR : IsManifold 𝓘(ℝ, E) ∞ M,
    letI : IsManifold 𝓘(ℝ, E) ∞ M := hR
    (∀ c : OpenPartialHomeomorph M E,
      c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M →
      c ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) ∧
    ∃! J : ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] E) ∞
        (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x),
      (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        J x (J x v) = -v) ∧
      (∀ (c : OpenPartialHomeomorph M E),
        c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M →
        ∀ (x : M), x ∈ c.source →
          let D : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).toContinuousLinearMap.comp
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M => c y) x)
          D.IsInvertible ∧
          (∀ v : TangentSpace 𝓘(ℝ, E) x,
            D (J x v) = Complex.I • D v) ∧
          (∀ v : TangentSpace 𝓘(ℝ, E) x,
            J x v = D.inverse (Complex.I • D v)))

end

end CanonicalComplexTangentPreparation

namespace ComplexManifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def realNormedSpace : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

attribute [local instance] realNormedSpace

/-- A smooth complex manifold is real-smooth on its original topology and charts,
with the real scalar structure computed from the complex one. -/
theorem realIsManifold : IsManifold 𝓘(ℝ, E) ∞ M := by
  apply isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ M
  intro e e' he he'
  have hc := (𝓘(ℂ, E)).contDiffOn_extendCoordChange (n := ∞)
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) he)
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) he')
  simpa only [mfld_simps] using hc.restrict_scalars ℝ

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Every holomorphic maximal chart is a real-smooth maximal chart on the same base. -/
theorem maximalAtlas_real {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) :
    c ∈ maximalAtlas 𝓘(ℝ, E) ∞ M := by
  have hle : contDiffGroupoid ∞ 𝓘(ℂ, E) ≤ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
    intro f hf
    constructor
    · simpa only [contDiffPregroupoid, mfld_simps] using hf.1.restrict_scalars ℝ
    · simpa only [contDiffPregroupoid, mfld_simps] using hf.2.restrict_scalars ℝ
  exact StructureGroupoid.maximalAtlas_mono hle hc

private theorem fderiv_real_commutes_I {f : E → E} {x : E}
    (hf : DifferentiableAt ℂ f x) (v : E) :
    fderiv ℝ f x (Complex.I • v) = Complex.I • fderiv ℝ f x v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f x).map_smul Complex.I v

private theorem realSmooth : IsManifold 𝓘(ℝ, E) ∞ M := realIsManifold

attribute [local instance] realSmooth

/-- The actual real derivative of a chart, with only the canonical identification
of the tangent of the target normed space with its model. -/
def chartDerivative (c : OpenPartialHomeomorph M E) (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c x)).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M => c y) x)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The derivative of an actual holomorphic chart is invertible on its source. -/
theorem chartDerivative_isInvertible {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M} (hx : x ∈ c.source) :
    (chartDerivative c x).IsInvertible := by
  have hc1 : c ∈ maximalAtlas 𝓘(ℝ, E) 1 M :=
    maximalAtlas_subset_of_le (by simp) (maximalAtlas_real hc)
  have h : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M => c y) x).IsInvertible := by
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.extend 𝓘(ℝ, E)) x).IsInvertible
    exact isInvertible_mfderiv_extend (I := 𝓘(ℝ, E)) hc1 hx
  exact ContinuousLinearMap.isInvertible_equiv.comp h

private def modelJ : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

private theorem modelJ_sq (v : E) : modelJ (modelJ v) = -v := by
  simp only [modelJ, ContinuousLinearMap.lsmul_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem chartDerivative_self (x : M) :
    (chartDerivative (chartAt E x) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  ext v
  have h := mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := x)
  have hv := congrArg (fun L => L v) h
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x) v = v at hv
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x) v = v
  exact hv

private def rawJ (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (chartDerivative (chartAt E x) x).inverse ∘L modelJ ∘L chartDerivative (chartAt E x) x

private theorem rawJ_eq_modelJ (x : M) : (rawJ x : E →L[ℝ] E) = modelJ (E := E) := by
  ext v
  change (chartDerivative (chartAt E x) x).inverse
    (modelJ (E := E) ((chartDerivative (chartAt E x) x : E →L[ℝ] E) v)) = modelJ (E := E) v
  apply (chartDerivative_isInvertible
    (chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x) (mem_chart_source E x)).inverse_apply_eq.mpr
  rw [chartDerivative_self]
  rfl

private theorem tangentCoordChange_commutes_I (a b z : M)
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) a).source ∩ (extChartAt 𝓘(ℝ, E) b).source) (v : E) :
    tangentCoordChange 𝓘(ℝ, E) a b z (modelJ (E := E) v) =
      modelJ (E := E) (tangentCoordChange 𝓘(ℝ, E) a b z v) := by
  have hzC : z ∈ (extChartAt 𝓘(ℂ, E) a).source ∩ (extChartAt 𝓘(ℂ, E) b).source := by
    simpa only [mfld_simps] using hz
  have hd : DifferentiableAt ℂ ((chartAt E b) ∘ (chartAt E a).symm) (chartAt E a z) := by
    simpa only [mfld_simps, differentiableWithinAt_univ] using
      (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, E)) hzC).differentiableWithinAt
  simpa only [tangentCoordChange_def, mfld_simps, fderivWithin_univ,
    modelJ, ContinuousLinearMap.lsmul_apply] using
    fderiv_real_commutes_I hd v

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem chartDerivative_commutes_I {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M} (hx : x ∈ c.source) (v : E) :
    (chartDerivative c x : E →L[ℝ] E) (modelJ (E := E) v) =
      modelJ (E := E) ((chartDerivative c x : E →L[ℝ] E) v) := by
  have hcC1 : c ∈ maximalAtlas 𝓘(ℂ, E) 1 M := maximalAtlas_subset_of_le (by simp) hc
  have hcR1 : c ∈ maximalAtlas 𝓘(ℝ, E) 1 M :=
    maximalAtlas_subset_of_le (by simp) (maximalAtlas_real hc)
  have hmC := mdifferentiableAt_of_mem_maximalAtlas hcC1 hx
  have hmR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M => c y) x :=
    mdifferentiableAt_of_mem_maximalAtlas hcR1 hx
  have hd : DifferentiableAt ℂ (c ∘ (chartAt E x).symm) (chartAt E x x) := by
    simpa only [writtenInExtChartAt, mfld_simps, differentiableWithinAt_univ] using
      hmC.differentiableWithinAt_writtenInExtChartAt
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M => c y) x) (modelJ (E := E) v) =
    modelJ (E := E) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : M => c y) x) v)
  rw [mfderiv, ite_eq_left hmR]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  change (fderiv ℝ (c ∘ (chartAt E x).symm) (chartAt E x x)) (modelJ (E := E) v) =
    modelJ (E := E) ((fderiv ℝ (c ∘ (chartAt E x).symm) (chartAt E x x)) v)
  simpa only [modelJ, ContinuousLinearMap.lsmul_apply] using
    fderiv_real_commutes_I hd v

private theorem rawJ_coordinates (x₀ x : M) (hx : x ∈ (chartAt E x₀).source) :
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id rawJ x₀ x = modelJ (E := E) := by
  rw [inTangentCoordinates_eq id id rawJ hx hx]
  ext v
  change tangentCoordChange 𝓘(ℝ, E) x x₀ x
    ((rawJ x : E →L[ℝ] E) (tangentCoordChange 𝓘(ℝ, E) x₀ x x v)) = modelJ (E := E) v
  have hself : x ∈ (extChartAt 𝓘(ℝ, E) x).source := by
    simp only [mfld_simps]
  have hx₀ : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by simpa only [mfld_simps] using hx
  calc
    tangentCoordChange 𝓘(ℝ, E) x x₀ x
        ((rawJ x : E →L[ℝ] E) (tangentCoordChange 𝓘(ℝ, E) x₀ x x v)) =
        tangentCoordChange 𝓘(ℝ, E) x x₀ x
          (modelJ (E := E) (tangentCoordChange 𝓘(ℝ, E) x₀ x x v)) :=
      congrArg (fun w : E => tangentCoordChange 𝓘(ℝ, E) x x₀ x w)
        (congrArg (fun L : E →L[ℝ] E => L (tangentCoordChange 𝓘(ℝ, E) x₀ x x v))
          (rawJ_eq_modelJ x))
    _ = modelJ (E := E) (tangentCoordChange 𝓘(ℝ, E) x x₀ x
        (tangentCoordChange 𝓘(ℝ, E) x₀ x x v)) :=
      tangentCoordChange_commutes_I x x₀ x ⟨hself, hx₀⟩ _
    _ = modelJ (E := E) v := congrArg (modelJ (E := E))
      ((tangentCoordChange_comp (I := 𝓘(ℝ, E)) ⟨⟨hx₀, hself⟩, hx₀⟩).trans
        (tangentCoordChange_self (I := 𝓘(ℝ, E)) hx₀))

private theorem rawJ_smooth :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E) x (rawJ (E := E) (M := M) x)) := by
  intro x₀
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
    (fun x => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id rawJ x₀ x) x₀
  apply (contMDiffAt_const (c := modelJ (E := E))).congr_of_eventuallyEq
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  exact rawJ_coordinates x₀ x hx

/-- The canonical complex structure as a genuine smooth section of the native real
tangent endomorphism bundle, constructed from the original complex charts. -/
def canonicalRealTangentJ : ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] E) ∞
    (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :=
  ⟨rawJ (E := E) (M := M), rawJ_smooth (E := E) (M := M)⟩

/-- The constructed native tangent endomorphism squares to minus the identity. -/
theorem canonicalRealTangentJ_sq (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    canonicalRealTangentJ x (canonicalRealTangentJ x v) = -v := by
  change rawJ x (rawJ x v) = -v
  have h1 := congrArg (fun L : E →L[ℝ] E => L (rawJ x v)) (rawJ_eq_modelJ x)
  have h2 := congrArg (modelJ (E := E))
    (congrArg (fun L : E →L[ℝ] E => L v) (rawJ_eq_modelJ x))
  exact h1.trans (h2.trans (modelJ_sq (E := E) v))

/-- Every actual holomorphic chart intertwines the SAME constructed smooth section
with multiplication by `i` in its complex model. -/
theorem chartDerivative_canonicalRealTangentJ {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M} (hx : x ∈ c.source)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    chartDerivative c x (canonicalRealTangentJ x v) = Complex.I • chartDerivative c x v := by
  change (chartDerivative c x : E →L[ℝ] E) ((rawJ x : E →L[ℝ] E) v) =
    modelJ (E := E) ((chartDerivative c x : E →L[ℝ] E) v)
  exact (congrArg (fun w : E => (chartDerivative c x : E →L[ℝ] E) w)
    (congrArg (fun L : E →L[ℝ] E => L v) (rawJ_eq_modelJ x))).trans
      (chartDerivative_commutes_I hc hx v)

/-- The actual inverse-chart formula follows from invertibility on the chart source. -/
theorem canonicalRealTangentJ_chart_inverse {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M} (hx : x ∈ c.source)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    canonicalRealTangentJ x v =
      (chartDerivative c x).inverse (Complex.I • chartDerivative c x v) := by
  symm
  exact (chartDerivative_isInvertible hc hx).inverse_apply_eq.mpr
    (chartDerivative_canonicalRealTangentJ hc hx v).symm

/-- All-chart intertwining characterizes the constructed native smooth section. -/
theorem canonicalRealTangentJ_unique
    (K : ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x))
    (hK : ∀ (c : OpenPartialHomeomorph M E), c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M →
      ∀ x ∈ c.source, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        chartDerivative c x (K x v) = Complex.I • chartDerivative c x v) :
    K = canonicalRealTangentJ := by
  ext x v
  have hc := chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hx := mem_chart_source E x
  have heq := (hK (chartAt E x) hc x hx v).trans
    (chartDerivative_canonicalRealTangentJ hc hx v).symm
  obtain ⟨A, hA⟩ := chartDerivative_isInvertible hc hx
  apply A.injective
  change (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E) (K x v) =
    (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E) (canonicalRealTangentJ x v)
  rw [hA]
  exact heq

/-- The ENTIRE approved original family, with the original topology, real scalar
restriction, produced manifold structure and every native chart law unchanged. -/
theorem canonicalRealTangentJ_contract :
    CanonicalComplexTangentPreparation.CanonicalRealTangentJContract E M := by
  refine ⟨realIsManifold, ?_, ?_⟩
  · exact fun c hc => maximalAtlas_real hc
  · refine ⟨canonicalRealTangentJ, ⟨canonicalRealTangentJ_sq, ?_⟩, ?_⟩
    · intro c hc x hx
      exact ⟨chartDerivative_isInvertible hc hx,
        chartDerivative_canonicalRealTangentJ hc hx, canonicalRealTangentJ_chart_inverse hc hx⟩
    · intro K hK
      exact canonicalRealTangentJ_unique K (fun c hc x hx => (hK.2 c hc x hx).2.1)

end

end ComplexManifold
