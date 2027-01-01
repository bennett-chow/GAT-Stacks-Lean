import IndexTheory.Index.RetainedHalfspaceQuotient
import IndexTheory.Index.RadiusPhaseTransition
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RadiusBoundaryChartData
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open RetainedRadiusHalfspace
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- An actual local radius-phase chart with explicit analytic data and exact
relative retained membership. The derivative and all carriers are supplied
literally by the local producer; no quotient chart or manifold is assumed. -/
structure Data (f : A × E → F) (ℓ : E →L[ℂ] ℂ)
    (P : (A × E) →L[ℝ] K) (c : ℝ) (S : Set (A × E))
    (D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)) where
  rightInverse : ((F × ℝ) × ℝ) →L[ℝ] A × E
  comp_rightInverse : D.comp rightInverse=ContinuousLinearMap.id ℝ _
  chart : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))
  chart_eq : (chart : (A × E) → D.ker × ((F × ℝ) × ℝ))=
    coordinateMap D rightInverse comp_rightInverse (radiusPhaseEquation f ℓ P c)
  source_positive : ∀ x ∈ chart.source, 0<(ℓ x.2).re
  local_member : ∀ x ∈ chart.source, x ∈ S ↔ f x=0 ∧ c≤radiusSq P x
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target

variable {f : A × E → F} {ℓ : E →L[ℂ] ℂ} {P : (A × E) →L[ℝ] K}
  {c : ℝ} {S : Set (A × E)} {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}

/-- The exact relative parameter domain in the literal inherited halfspace. -/
def Data.parameterDomain (C : Data f ℓ P c S D) : Set (Halfspace D) :=
  RetainedRadiusHalfspace.parameterDomain C.chart

/-- Original retained representative selected by the actual inverse chart. -/
def Data.representative (C : Data f ℓ P c S D) (v : C.parameterDomain) : S :=
  (parameterSlice C.chart f ℓ P c C.chart_eq S C.source_positive C.local_member v).val

@[simp] theorem Data.representative_val (C : Data f ℓ P c S D) (v : C.parameterDomain) :
    (C.representative v).val=radiusParametrization C.chart v.val.val :=
  parameterSlice_val C.chart f ℓ P c C.chart_eq S C.source_positive C.local_member v

/-- Exact source, target and both coordinate formulas for an original orbit
quotient chart produced by the local retained-halfspace theorem. -/
def Data.Spec (C : Data f ℓ P c S D) (act : MulAction Circle S)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D)) : Prop :=
  q.source=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
    {x : S | x.val ∈ C.chart.source ∧ x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} ∧
  q.target=C.parameterDomain ∧
  (∀ v : C.parameterDomain, q (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
    (C.representative v))=v.val) ∧
  (∀ v : C.parameterDomain, q.symm v.val=@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
    (C.representative v))

theorem Data.exists_spec (C : Data f ℓ P c S D)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S) (hc : @ContinuousSMul Circle S act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (x : S) (hx : x.val ∈ C.chart.source) (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    ∃ q, C.Spec act q := by
  obtain ⟨q,hs,ht,_,_,hforward,hinverse⟩ := RetainedHalfspaceQuotient.exists_quotient_chart
    C.chart f ℓ P c C.chart_eq S C.source_positive C.local_member hS act hc ha x hx hphase
  exact ⟨q,hs,ht,hforward,hinverse⟩

end IndexTheory.Index.RadiusBoundaryChartData
#lint- only unusedArguments simpNF synTaut
