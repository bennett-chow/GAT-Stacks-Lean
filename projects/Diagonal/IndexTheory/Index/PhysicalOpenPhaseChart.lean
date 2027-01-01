import IndexTheory.Index.PhysicalOpenPhaseEmbedding
import IndexTheory.Index.ParameterQuotientChart

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhysicalOpenPhaseChart
open Set Topology RegularPhaseSlice PhysicalOpenPhaseDomain
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (S : Set (P × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  (a : MulAction Circle S) (hc : @ContinuousSMul Circle S a.toSMul _ _)
  (ha : ∀ (z : Circle) (x : S),
    (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
  (l : E →L[ℂ] ℂ)

def parametrization : domain S u l → UniversalCircleQuotient4.orbitQuotient a :=
  Classical.choose (PhysicalOpenPhaseEmbedding.exists_open_embedding S u hS a hc ha l)

theorem parametrization_isOpenEmbedding :
    IsOpenEmbedding (parametrization S u hS a hc ha l) :=
  (Classical.choose_spec (PhysicalOpenPhaseEmbedding.exists_open_embedding S u hS a hc ha l)).1

theorem parametrization_original (x : domain S u l) :
    parametrization S u hS a hc ha l x=
      @Quotient.mk S (@MulAction.orbitRel Circle S _ a)
        ⟨realization u l x.val,x.property.1⟩ :=
  (Classical.choose_spec (PhysicalOpenPhaseEmbedding.exists_open_embedding S u hS a hc ha l)).2.1 x

theorem parametrization_range :
    range (parametrization S u hS a hc ha l)=
      @Quotient.mk S (@MulAction.orbitRel Circle S _ a) '' {x : S | l (u+x.val.2)≠0} :=
  (Classical.choose_spec (PhysicalOpenPhaseEmbedding.exists_open_embedding S u hS a hc ha l)).2.2

/-- A genuine ambient phase quotient chart with the original hyperplane model.
The nonempty domain is supplied by any point of the actual functional patch. -/
def chart (hopen : IsOpen S) [Nonempty (domain S u l)] :
    OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient a)
      (phaseFunctional (A := P) l).ker :=
  ParameterQuotientChart.chart (isOpen_domain S hopen u l)
    (parametrization S u hS a hc ha l) (parametrization_isOpenEmbedding S u hS a hc ha l)

theorem chart_source (hopen : IsOpen S) [Nonempty (domain S u l)] :
    (chart S u hS a hc ha l hopen).source=
      @Quotient.mk S (@MulAction.orbitRel Circle S _ a) '' {x : S | l (u+x.val.2)≠0} := by
  rw [chart,ParameterQuotientChart.chart_source,parametrization_range]

theorem chart_target (hopen : IsOpen S) [Nonempty (domain S u l)] :
    (chart S u hS a hc ha l hopen).target=domain S u l :=
  ParameterQuotientChart.chart_target _ _ _

theorem chart_apply (hopen : IsOpen S) [Nonempty (domain S u l)] (x : domain S u l) :
    chart S u hS a hc ha l hopen
      (@Quotient.mk S (@MulAction.orbitRel Circle S _ a)
        ⟨realization u l x.val,x.property.1⟩)=x.val := by
  rw [← parametrization_original S u hS a hc ha l x]
  exact ParameterQuotientChart.chart_apply _ _ _ x

theorem chart_inverse_original (hopen : IsOpen S) [Nonempty (domain S u l)]
    (x : (phaseFunctional (A := P) l).ker) (hx : x ∈ domain S u l) :
    (chart S u hS a hc ha l hopen).symm x=
      @Quotient.mk S (@MulAction.orbitRel Circle S _ a)
        ⟨realization u l x,hx.1⟩ := by
  rw [chart,ParameterQuotientChart.chart_symm_apply _ _ _ _ hx]
  exact parametrization_original S u hS a hc ha l ⟨x,hx⟩

end IndexTheory.Index.PhysicalOpenPhaseChart
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalOpenPhaseChart.chart_inverse_original
#print axioms IndexTheory.Index.PhysicalOpenPhaseChart.chart_inverse_original
#lint- only unusedArguments simpNF synTaut
