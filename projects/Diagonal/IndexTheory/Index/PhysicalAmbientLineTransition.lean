import IndexTheory.Index.PhysicalAmbientQuotientManifold
import IndexTheory.Index.PhysicalAmbientLineCoefficient
import IndexTheory.Index.ChartAmbientSmoothFunction

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.PhysicalAmbientLineTransition
open Set Topology Filter IsManifold RegularPhaseSlice PhysicalOpenPhaseDomain
open scoped ContDiff Manifold
open PhysicalAmbientQuotientManifold
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  (S : Set (P × E)) (u : E)
  (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
  [a : MulAction Circle S] (hc : ContinuousSMul Circle S)
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hopen : IsOpen S) (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty S → l₀≠0)
  (w : ∀ q : UniversalCircleQuotient4.orbitQuotient a, Witness S u hS hc ha hopen q)

/-- The genuine physical weight-one scalar cocycle is smooth on every full
functional overlap in the constructed original ambient quotient atlas. -/
theorem transition_contMDiffOn (l m : E →L[ℂ] ℂ) :
    let := chartedSpace S u hS hc ha hopen l₀ h₀ w
    ContMDiffOn 𝓘(ℝ,(phaseFunctional (A := P) l₀).ker) 𝓘(ℝ,ℂ) ∞
      (fun q => ((CircleCoordinateBundle.transition
        (PhysicalPrincipalBundle.coordinate S u) l m q : Circle):ℂ))
      (CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) l ∩
        CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) m) := by
  dsimp only
  let := chartedSpace S u hS hc ha hopen l₀ h₀ w
  let := isManifold S u hS hc ha hopen l₀ h₀ w
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  let := (w x).domainNonempty
  let t := chartAt (phaseFunctional (A := P) l₀).ker x
  let c := PhysicalOpenPhaseChart.chart S u hS a hc ha (w x).functional hopen
  let d := PhysicalPhaseCommonModel.coordinates (P := P) (w x).functional l₀
    (w x).nonzero (h₀ ⟨x.out⟩)
  let coef : (phaseFunctional (A := P) l₀).ker → ℂ :=
    fun v => PhysicalAmbientLineCoefficient.coefficient u (w x).functional l m (d.symm v)
  have he (y : UniversalCircleQuotient4.orbitQuotient a) : d.symm (t y)=c y := by
    change d.symm (d (c y))=c y
    exact d.symm_apply_apply _
  have hd := PhysicalAmbientLineCoefficient.chart_formula S u hS hc ha hopen
    (w x).functional l m x (w x).covers hx.1 hx.2
  have hg : ContDiffAt ℝ ∞ coef (t x) := by
    have hs := PhysicalAmbientLineCoefficient.coefficient_contDiffAt u (w x).functional l m
      (c x) hd.1 hd.2.1
    have hs' : ContDiffAt ℝ ∞ (PhysicalAmbientLineCoefficient.coefficient u (w x).functional l m)
        (d.symm (t x)) := by rwa [he]
    exact hs'.comp (t x) d.symm.contDiff.contDiffAt
  apply ChartAmbientSmoothFunction.contMDiffAt_of_extension
    (I := 𝓘(ℝ,(phaseFunctional (A := P) l₀).ker)) t
    (chart_mem_maximalAtlas x) x (mem_chart_source _ x) _ coef hg
  filter_upwards [c.open_source.mem_nhds (w x).covers,
    (CircleCoordinatePrincipal.isOpen_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) l).mem_nhds hx.1,
    (CircleCoordinatePrincipal.isOpen_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) m).mem_nhds hx.2] with y hy hyl hym
  change _=PhysicalAmbientLineCoefficient.coefficient u (w x).functional l m (d.symm (t y))
  rw [he]
  exact (PhysicalAmbientLineCoefficient.chart_formula S u hS hc ha hopen
    (w x).functional l m y hy hyl hym).2.2

end IndexTheory.Index.PhysicalAmbientLineTransition
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalAmbientLineTransition.transition_contMDiffOn
#print axioms IndexTheory.Index.PhysicalAmbientLineTransition.transition_contMDiffOn
#lint- only unusedArguments simpNF synTaut
