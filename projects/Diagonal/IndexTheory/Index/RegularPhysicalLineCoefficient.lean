import IndexTheory.Index.BoundaryLineAtlas
import IndexTheory.Index.PhysicalLineCoordinateChange
import IndexTheory.Index.RegularFiberQuotientCompatibility

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RegularPhysicalLineCoefficient
open Set Topology Bundle
open scoped ContDiff
open PositivePhaseChartData RegularFiberQuotientPatch RegularFiberQuotientCompatibility
open SplitSubmersionLevelSet
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}

/-- Actual weight-one phase coefficient in the original two-equation chart,
with the original physical spinor shift retained. -/
def coefficient (A : Data f g u ψ a) (η : Z) (l m : E →L[ℂ] ℂ)
    (v : (derivative f g u ψ a).ker) : ℂ :=
  PhysicalLineTransitionSmooth.coefficient u l m (parametrization A.chart ((0,0),η) v)

/-- The complete functional-nonzero overlap in the actual parameter domain. -/
def domain (A : Data f g u ψ a) (η : Z) (l m : E →L[ℂ] ℂ) :
    Set (derivative f g u ψ a).ker :=
  {v | v ∈ parameterDomain A.chart ((0,0),η) ∧
    l (u+(parametrization A.chart ((0,0),η) v).2)≠0 ∧
    m (u+(parametrization A.chart ((0,0),η) v).2)≠0}

/-- Genuine smooth ambient extension on the whole regular chart overlap. -/
theorem coefficient_contDiffOn (A : Data f g u ψ a) (η : Z) (l m : E →L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (coefficient A η l m) (domain A η l m) := by
  intro v hv
  have hs := (contDiffOn_parametrization A.chart A.inverse_smooth ((0,0),η)).contDiffAt
    ((isOpen_parameterDomain A.chart ((0,0),η)).mem_nhds hv.1)
  exact ((PhysicalLineTransitionSmooth.coefficient_contDiffAt u l m hv.2.1 hv.2.2).comp v hs).contDiffWithinAt

omit [IsScalarTower ℝ ℂ E] in
/-- This scalar is the actual principal transition on the literal original
solution quotient chart, before any excision or retained-subset construction. -/
theorem transition_chart (A : Data f g u ψ a) (η : Z)
    [act : MulAction Circle (equationFiber f g η)]
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ a).ker) (hq : Spec A η act q)
    (l m : E →L[ℂ] ℂ) (v : (derivative f g u ψ a).ker)
    (hv : v ∈ parameterDomain A.chart ((0,0),η))
    (hl : l (u+(parametrization A.chart ((0,0),η) v).2)≠0)
    (hm : m (u+(parametrization A.chart ((0,0),η) v).2)≠0) :
    ((CircleCoordinateBundle.transition
      (PhysicalPrincipalBundle.coordinate (equationFiber f g η) u) l m
      (q.symm v) : Circle) : ℂ)=coefficient A η l m v := by
  rw [hq.2.2.2 ⟨v,hv⟩]
  have h := PhysicalLineTransitionSmooth.transition_projection (equationFiber f g η) u ha l m
    (parameterSlice A η ⟨v,hv⟩).val
    (by simpa only [parameterSlice_val] using hl)
    (by simpa only [parameterSlice_val] using hm)
  simpa only [parameterSlice_val,coefficient] using h

/-- The actual complex line scalar action is smooth as a real map on the full
coordinate overlap, including the original complex fiber coordinate. -/
theorem fiberMap_contDiffOn (A : Data f g u ψ a) (η : Z) (l m : E →L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun z : (derivative f g u ψ a).ker × ℂ => coefficient A η l m z.1*z.2)
      (Prod.fst ⁻¹' domain A η l m) :=
  ((coefficient_contDiffOn A η l m).comp contDiffOn_fst (fun _ h => h)).mul contDiffOn_snd

omit [IsScalarTower ℝ ℂ E] in
/-- The whole genuine native coefficient domain is open. -/
theorem isOpen_domain (A : Data f g u ψ a) (η : Z) (l m : E →L[ℂ] ℂ) :
    IsOpen (domain A η l m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hd := (isOpen_parameterDomain A.chart ((0,0),η)).mem_nhds hv.1
  have hs := ((contDiffOn_parametrization A.chart A.inverse_smooth ((0,0),η)).contDiffAt hd).continuousAt
  have hu : ContinuousAt (fun w : (derivative f g u ψ a).ker =>
      u+(parametrization A.chart ((0,0),η) w).2) v := continuousAt_const.add hs.snd
  exact Filter.inter_mem hd (Filter.inter_mem
    ((l.continuous.continuousAt.comp hu).preimage_mem_nhds (isOpen_ne.mem_nhds hv.2.1))
    ((m.continuous.continuousAt.comp hu).preimage_mem_nhds (isOpen_ne.mem_nhds hv.2.2)))

omit [IsScalarTower ℝ ℂ E] in
/-- Actual quotient functional patches give the exact nonzero conditions on
the recovered original inverse-chart representative. -/
theorem chart_formula (A : Data f g u ψ a) (η : Z)
    [act : MulAction Circle (equationFiber f g η)]
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ a).ker) (hq : Spec A η act q)
    (l m : E →L[ℂ] ℂ) (x : UniversalCircleQuotient4.orbitQuotient act) (hx : x ∈ q.source)
    (hl : x ∈ CircleCoordinatePrincipal.chartDomain
      (PhysicalPrincipalBundle.coordinate (equationFiber f g η) u) l)
    (hm : x ∈ CircleCoordinatePrincipal.chartDomain
      (PhysicalPrincipalBundle.coordinate (equationFiber f g η) u) m) :
    q x ∈ domain A η l m ∧
      ((CircleCoordinateBundle.transition
        (PhysicalPrincipalBundle.coordinate (equationFiber f g η) u) l m x : Circle) : ℂ)=
        coefficient A η l m (q x) := by
  have hv : q x ∈ parameterDomain A.chart ((0,0),η) := by
    rw [← hq.2.1]; exact q.map_source hx
  have hr : OrbitPrincipalFiber.projection (parameterSlice A η ⟨q x,hv⟩).val=x :=
    (hq.2.2.2 ⟨q x,hv⟩).symm.trans (q.left_inv hx)
  have hl' : l (u+(parametrization A.chart ((0,0),η) (q x)).2)≠0 := by
    have h := (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant (equationFiber f g η) u ha) l
      (parameterSlice A η ⟨q x,hv⟩).val).mp (by rwa [hr])
    simpa only [PhysicalPrincipalBundle.coordinate,ContinuousMap.coe_mk,parameterSlice_val] using h
  have hm' : m (u+(parametrization A.chart ((0,0),η) (q x)).2)≠0 := by
    have h := (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant (equationFiber f g η) u ha) m
      (parameterSlice A η ⟨q x,hv⟩).val).mp (by rwa [hr])
    simpa only [PhysicalPrincipalBundle.coordinate,ContinuousMap.coe_mk,parameterSlice_val] using h
  refine ⟨⟨hv,hl',hm'⟩,?_⟩
  simpa only [q.left_inv hx] using transition_chart A η ha q hq l m (q x) hv hl' hm'

end IndexTheory.Index.RegularPhysicalLineCoefficient
#lint- only unusedArguments simpNF synTaut
