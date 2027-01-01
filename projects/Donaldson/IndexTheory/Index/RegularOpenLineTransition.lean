import IndexTheory.Index.RegularPhysicalLineCoefficient
import IndexTheory.Index.ChartAmbientSmoothFunction
import IndexTheory.Index.RetainedPhysicalQuotient
import IndexTheory.Index.IrreducibleAtlasRepresentatives

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RegularOpenLineTransition
open Set Topology Filter IsManifold
open scoped ContDiff Manifold
open PositivePhaseChartData RegularFiberQuotientPatch RegularFiberQuotientCompatibility
open IrreducibleQuotientManifold
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
  [act : MulAction Circle (equationFiber f g η)]

/-- The actual physical scalar cocycle is smooth on every complete overlap
of the accepted original irreducible quotient atlas. The same original phase
witnesses construct the manifold and give the smooth coefficient extension. -/
theorem transition_contMDiffOn
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q)
    (l m : E →L[ℂ] ℂ) :
    let hc := RetainedPhysicalQuotient.continuous_actual_action (equationFiber f g η) u act ha
    let := chartedSpace act hc k w
    ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat)) 𝓘(ℝ,ℂ) ∞
      (fun q : openLocus (u := u) act hc =>
        ((CircleCoordinateBundle.transition
          (PhysicalPrincipalBundle.coordinate (equationFiber f g η) u) l m q.val : Circle) : ℂ))
      (Subtype.val ⁻¹' (CircleCoordinatePrincipal.chartDomain
        (PhysicalPrincipalBundle.coordinate (equationFiber f g η) u) l ∩
        CircleCoordinatePrincipal.chartDomain
          (PhysicalPrincipalBundle.coordinate (equationFiber f g η) u) m)) := by
  dsimp only
  let hc := RetainedPhysicalQuotient.continuous_actual_action (equationFiber f g η) u act ha
  let := chartedSpace act hc k w
  let := isManifold hS act hc ha k w
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  let t := chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) x
  let cD := PositivePhaseFixedModel.coordinates (w x).data k (w x).index_eq
  let coef : EuclideanSpace ℝ (Fin (2*k-1).toNat) → ℂ :=
    fun v => RegularPhysicalLineCoefficient.coefficient (w x).data η l m (cD.symm v)
  have he (y : openLocus (u := u) act hc) : cD.symm (t y)=(w x).chart y.val := by
    change cD.symm (cD ((w x).chart y.val))=(w x).chart y.val
    exact cD.symm_apply_apply _
  have hd := (RegularPhysicalLineCoefficient.chart_formula (w x).data η ha
    (w x).chart (w x).spec l m x.val (w x).covers hx.1 hx.2).1
  have hg : ContDiffAt ℝ ∞ coef (t x) := by
    have h := (RegularPhysicalLineCoefficient.coefficient_contDiffOn (w x).data η l m).contDiffAt
      ((RegularPhysicalLineCoefficient.isOpen_domain (w x).data η l m).mem_nhds hd)
    have h' : ContDiffAt ℝ ∞ (RegularPhysicalLineCoefficient.coefficient (w x).data η l m)
        (cD.symm (t x)) := by rwa [he]
    exact h'.comp (t x) cD.symm.contDiff.contDiffAt
  apply ChartAmbientSmoothFunction.contMDiffAt_of_extension
    (I := 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))) t
    (chart_mem_maximalAtlas x) x (mem_chart_source _ x) _ coef hg
  filter_upwards [((w x).chart.open_source.preimage continuous_subtype_val).mem_nhds (w x).covers,
    ((CircleCoordinatePrincipal.isOpen_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant (equationFiber f g η) u ha) l).preimage
        continuous_subtype_val).mem_nhds hx.1,
    ((CircleCoordinatePrincipal.isOpen_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant (equationFiber f g η) u ha) m).preimage
        continuous_subtype_val).mem_nhds hx.2] with y hy hyl hym
  change _=RegularPhysicalLineCoefficient.coefficient (w x).data η l m (cD.symm (t y))
  rw [he]
  exact (RegularPhysicalLineCoefficient.chart_formula (w x).data η ha
    (w x).chart (w x).spec l m y.val hy hyl hym).2

end IndexTheory.Index.RegularOpenLineTransition
#lint- only unusedArguments simpNF synTaut
