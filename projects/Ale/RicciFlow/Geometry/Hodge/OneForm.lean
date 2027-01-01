/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness
import DifferentialGeometry.Geometry.Hodge.Codifferential
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts

/-!
# The geometric codifferential on smooth one-forms

We use the existing manifold differential forms, actual metric sharp, and actual
Riemannian volume measure. The codifferential of a one-form is minus the divergence
of its metric dual vector field. Its adjoint identity with the ordinary exterior
derivative is proved from the divergence theorem.

The pointwise pairing is the explicit pullback of the metric along sharp. It does
not replace the operator norm on continuous alternating maps by a Hilbert norm.
At degree one there is no factorial normalization factor.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.DifferentialForm

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth alternating one-form as its actual smooth cotangent section. -/
def toCotangent (α : DifferentialForm I M 1) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun x : M => TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun x := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm (α x)
  contMDiff_toFun := by
    intro x₀
    let ea := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x₀
    let ec := trivializationAt (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀
    apply (Bundle.Trivialization.contMDiffAt_section_iff ec
      (mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀)).mpr
    have ha : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) ∞
        (fun x : M => (ea ⟨x, α x⟩).2) x₀ :=
      (Bundle.Trivialization.contMDiffAt_section_iff ea
        (mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
            (Bundle.Trivial M ℝ)) x₀)).mp (α.contMDiff_toFun x₀)
    let L := (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp := L.contDiff.contMDiff.contMDiffAt.comp x₀ ha
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [ea.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) x₀), ec.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀)] with x hxa hxc
    ext v
    simp [L, ea, ec, hom_trivializationAt_apply,
      continuousAlternatingMap_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    rfl

@[simp]
theorem toCotangent_apply (α : DifferentialForm I M 1) (x : M)
    (v : TangentSpace I x) : toCotangent α x v = α x (fun _ : Fin 1 => v) := rfl

/-- Rebundling a one-form as a cotangent section preserves the actual form. -/
@[simp]
theorem ofCotangent_toCotangent (α : DifferentialForm I M 1) :
    ofCotangent (toCotangent α) (toCotangent α).contMDiff_toFun = α := by
  apply ContMDiffSection.ext
  intro x
  exact (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).apply_symm_apply (α x)

open Geometry.Operator Integral.DivergenceTheorem Integral.Measure

variable [Module.Finite ℝ E]

/-- The actual metric dual vector field of a smooth one-form. -/
def sharpOneForm (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun x := metricSharp g x (toCotangent α x).toLinearMap
  contMDiff_toFun := by
    apply metricSharp_contMDiff_total g
    intro γ j
    have htotal := ContMDiffOn.clm_bundle_apply
      (toCotangent α).contMDiff_toFun.contMDiffOn
      (Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) γ j)
    intro b hb
    have hb' : b ∈ (trivializationAt E (TangentSpace I) γ).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hb
    have h := htotal b hb'
    have hs := (Bundle.contMDiffWithinAt_section
      (F := ℝ) (E := Bundle.Trivial M ℝ)).mp h
    convert hs using 1 <;>
      simp [toCotangent, TangentBundle.trivializationAt_baseSet]
    rfl

@[simp]
theorem inner_sharpOneForm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) (v : TangentSpace I x) :
    g.inner x (sharpOneForm g α x) v = α x (fun _ : Fin 1 => v) :=
  inner_metricSharp g x (toCotangent α x).toLinearMap v

/-- Metric duality is additive on the actual smooth one-forms. -/
theorem sharpOneForm_add (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) :
    sharpOneForm g (α + β) = sharpOneForm g α + sharpOneForm g β := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective g x
  ext v
  change g.inner x (sharpOneForm g (α + β) x) v =
    g.inner x (sharpOneForm g α x + sharpOneForm g β x) v
  simp only [inner_sharpOneForm, map_add, add_apply]
  exact congrArg₂ (· + ·) (inner_sharpOneForm g α x v).symm
    (inner_sharpOneForm g β x v).symm

/-- Metric duality respects real scalar multiplication. -/
theorem sharpOneForm_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (α : DifferentialForm I M 1) :
    sharpOneForm g (c • α) = c • sharpOneForm g α := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective g x
  ext v
  change g.inner x (sharpOneForm g (c • α) x) v =
    g.inner x (c • sharpOneForm g α x) v
  simp only [inner_sharpOneForm, map_smul, smul_apply]
  exact congrArg (c * ·) (inner_sharpOneForm g α x v).symm

/-- Taking the metric dual cannot enlarge the support of a one-form. -/
theorem support_sharpOneForm_subset (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) :
    Function.support (sharpOneForm g α) ⊆ {x : M | α x ≠ 0} := by
  intro x hx
  by_contra hα
  have hαx : α x = 0 := not_ne_iff.mp hα
  apply hx
  change metricSharp g x ((ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm (α x)).toLinearMap = 0
  simp [hαx, metricSharp]
  rfl

/-- A compactly supported one-form has a compactly supported metric dual. -/
theorem hasCompactSupport_sharpOneForm [T2Space M] (g : SmoothRiemannianMetric I M)
    {α : DifferentialForm I M 1} (hα : IsCompact (closure {x : M | α x ≠ 0})) :
    HasCompactSupport (sharpOneForm g α) :=
  HasCompactSupport.of_support_subset_isCompact hα
    ((support_sharpOneForm_subset g α).trans subset_closure)

/-- The metric inner product of actual one-forms, without changing their operator norm. -/
def oneFormInner (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) : ℝ :=
  g.inner x (sharpOneForm g α x) (sharpOneForm g β x)

variable [I.Boundaryless] [T2Space M]

/-- Minus divergence of the metric dual, bundled as an actual zero-form. -/
def codifferentialOneForm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) : DifferentialForm I M 0 :=
  ofFunction (Geometry.Riemannian.Forms.codifferentialOfVectorField g (sharpOneForm g α))
    (Geometry.Riemannian.Forms.codifferentialOfVectorField_contMDiff g (sharpOneForm g α))

@[simp]
theorem toFunction_codifferentialOneForm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) :
    toFunction (codifferentialOneForm g α) = fun x => -divergenceG g (sharpOneForm g α) x :=
  toFunction_ofFunction _ _

/-- The geometric one-form codifferential as an actual linear operator on smooth forms. -/
def codifferentialOneFormLinear (g : SmoothRiemannianMetric I M) :
    DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 0 where
  toFun := codifferentialOneForm g
  map_add' α β := by
    apply zeroFormLinearEquiv.injective
    apply ContMDiffMap.ext
    intro x
    change toFunction (codifferentialOneForm g (α + β)) x =
      toFunction (codifferentialOneForm g α + codifferentialOneForm g β) x
    simp only [toFunction_add, Pi.add_apply, toFunction_codifferentialOneForm,
      sharpOneForm_add, divergence_g_add, neg_add_rev, add_comm]
  map_smul' c α := by
    apply zeroFormLinearEquiv.injective
    apply ContMDiffMap.ext
    intro x
    change toFunction (codifferentialOneForm g (c • α)) x =
      toFunction (c • codifferentialOneForm g α) x
    simp only [toFunction_smul, Pi.smul_apply, toFunction_codifferentialOneForm,
      sharpOneForm_smul, smul_eq_mul]
    have heq : smoothSmul (I := I) (fun _ : M => c) contMDiff_const
        (sharpOneForm g α) = c • sharpOneForm g α := by
      apply ContMDiffSection.ext
      intro y
      rfl
    have hdiv := divergence_g_smoothSmul g (fun _ : M => c) contMDiff_const
      (sharpOneForm g α) x
    rw [heq] at hdiv
    have hconst : tangentSectionAction (sharpOneForm g α) (fun _ : M => c) x = 0 := by
      simp [tangentSectionAction, mfderiv_const]
      rfl
    rw [hconst, add_zero] at hdiv
    rw [hdiv, mul_neg]

@[simp]
theorem codifferentialOneFormLinear_apply (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) :
    codifferentialOneFormLinear g α = codifferentialOneForm g α := rfl

variable [BoundarylessManifold I M]

omit [T2Space M] in
/-- The ordinary exterior derivative of a scalar function is metrically dual to its gradient. -/
theorem sharpOneForm_exteriorDerivative_ofFunction (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    sharpOneForm g (exteriorDerivative (ofFunction f hf)) = gradG g ⟨f, hf⟩ := by
  apply ContMDiffSection.ext
  intro x
  apply metricFlatLinear_injective g x
  ext v
  rw [metricFlatLinear_apply, metricFlatLinear_apply, inner_sharpOneForm]
  exact (exteriorDerivative_ofFunction_apply f hf x v).trans
    (inner_gradFun g f x v).symm

/-- On scalars this codifferential gives the existing nonnegative-sign form Laplacian. -/
theorem codifferentialOneForm_exteriorDerivative_ofFunction
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    toFunction (codifferentialOneForm g (exteriorDerivative (ofFunction f hf))) =
      Geometry.Riemannian.Forms.formLaplacianScalar g hf := by
  rw [toFunction_codifferentialOneForm, sharpOneForm_exteriorDerivative_ofFunction]
  rfl

/-- Adjointness of the actual ordinary exterior differential and one-form codifferential. -/
theorem integral_oneFormInner_exteriorDerivative [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : DifferentialForm I M 1)
    (hα : IsCompact (closure {x : M | α x ≠ 0})) :
    ∫ x, oneFormInner g (exteriorDerivative (ofFunction f hf)) α x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, f x * toFunction (codifferentialOneForm g α) x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hp : (fun x => oneFormInner g (exteriorDerivative (ofFunction f hf)) α x) =
      tangentSectionAction (sharpOneForm g α) f := by
    funext x
    rw [oneFormInner, sharpOneForm_exteriorDerivative_ofFunction]
    rw [g.symm]
    exact (tangentSectionAction_eq_inner_grad_g g ⟨f, hf⟩ (sharpOneForm g α) x).symm
  rw [hp, integral_tangentSectionAction_eq_neg_integral_smul_divergence g hf _
    (hasCompactSupport_sharpOneForm g hα)]
  simp only [toFunction_codifferentialOneForm, mul_neg, integral_neg]

/-- The adjoint identity stated entirely in the existing differential-form types. -/
theorem integral_oneFormInner_exteriorDerivative_zeroForm [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : DifferentialForm I M 0)
    (α : DifferentialForm I M 1) (hα : IsCompact (closure {x : M | α x ≠ 0})) :
    ∫ x, oneFormInner g (exteriorDerivative f) α x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, toFunction f x * toFunction (codifferentialOneForm g α) x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  simpa only [ofFunction_toFunction] using
    integral_oneFormInner_exteriorDerivative g (toFunction f) (contMDiff_toFunction f) α hα

/-- On a closed manifold, no support hypothesis is needed for the adjoint identity. -/
theorem integral_oneFormInner_exteriorDerivative_of_compact
    [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : DifferentialForm I M 0)
    (α : DifferentialForm I M 1) :
    ∫ x, oneFormInner g (exteriorDerivative f) α x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫ x, toFunction f x * toFunction (codifferentialOneForm g α) x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
  integral_oneFormInner_exteriorDerivative_zeroForm g f α
    isClosed_closure.isCompact

end DifferentialGeometry.DifferentialForm
