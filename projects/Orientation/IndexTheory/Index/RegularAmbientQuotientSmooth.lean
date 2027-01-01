import IndexTheory.Index.RegularAmbientQuotientMap
import IndexTheory.Index.PhysicalAmbientProjectionSmooth
import IndexTheory.Index.RegularOpenLineTransition

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.RegularAmbientQuotientSmooth
open Set Topology Filter IsManifold OrbitPrincipalFiber
open scoped ContDiff Manifold
open PositivePhaseChartData RegularFiberQuotientPatch RegularFiberQuotientCompatibility
open SplitSubmersionLevelSet IrreducibleQuotientManifold
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
  [act : MulAction Circle (equationFiber f g η)]

/-- The original regular equation quotient embeds smoothly in the full physical
configuration quotient. Its actual implicit-function representatives supply the
local lifts; smoothness of this inclusion is an output, not a new premise. -/
theorem contMDiff_map
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q) :
    let S := equationFiber f g η
    let N := NonzeroPhysicalConfiguration.configuration (A := P) u
    let aN := NonzeroPhysicalConfiguration.action (A := P) u
    let := aN
    let hcN := RetainedPhysicalQuotient.continuous_actual_action N u aN
      (NonzeroPhysicalConfiguration.action_formula u)
    ∀ (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty N → l₀≠0)
      (wN : ∀ q : UniversalCircleQuotient4.orbitQuotient aN,
        PhysicalAmbientQuotientManifold.Witness N u (NonzeroPhysicalConfiguration.invariant u)
          hcN (NonzeroPhysicalConfiguration.action_formula u)
          (NonzeroPhysicalConfiguration.isOpen_configuration u) q),
    let := PhysicalAmbientQuotientManifold.chartedSpace N u
      (NonzeroPhysicalConfiguration.invariant u) hcN (NonzeroPhysicalConfiguration.action_formula u)
      (NonzeroPhysicalConfiguration.isOpen_configuration u) l₀ h₀ wN
    let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
    let := chartedSpace act hc k w
    ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))
      𝓘(ℝ,(RegularPhaseSlice.phaseFunctional (A := P) l₀).ker) ∞
      (fun q : openLocus (u := u) act hc => RegularAmbientQuotientMap.map S u hS ha q) := by
  dsimp only
  intro l₀ h₀ wN
  let S := equationFiber f g η
  let N := NonzeroPhysicalConfiguration.configuration (A := P) u
  let aN := NonzeroPhysicalConfiguration.action (A := P) u
  let := aN
  let hcN := RetainedPhysicalQuotient.continuous_actual_action N u aN
    (NonzeroPhysicalConfiguration.action_formula u)
  let := PhysicalAmbientQuotientManifold.chartedSpace N u
    (NonzeroPhysicalConfiguration.invariant u) hcN (NonzeroPhysicalConfiguration.action_formula u)
    (NonzeroPhysicalConfiguration.isOpen_configuration u) l₀ h₀ wN
  let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
  let := chartedSpace act hc k w
  let := isManifold hS act hc ha k w
  let := PhysicalNonzeroOrbitLocus.action S u hS
  let e := PhysicalNonzeroOrbitLocus.quotientHomeomorph S u hS ha
  intro x
  let t := chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) x
  let cD := PositivePhaseFixedModel.coordinates (w x).data k (w x).index_eq
  have he (y : openLocus (u := u) act hc) : cD.symm (t y)=(w x).chart y.val := by
    change cD.symm (cD ((w x).chart y.val))=(w x).chart y.val
    exact cD.symm_apply_apply _
  have hd (y : openLocus (u := u) act hc) (hy : y.val ∈ (w x).chart.source) :
      (w x).chart y.val ∈ parameterDomain (w x).data.chart ((0,0),η) := by
    rw [← (w x).spec.2.1]
    exact (w x).chart.map_source hy
  let r (y : openLocus (u := u) act hc) (hy : y.val ∈ (w x).chart.source) :
      PhysicalNonzeroOrbitLocus.nonzero S u := by
    let p := parameterSlice (w x).data η ⟨(w x).chart y.val,hd y hy⟩
    refine ⟨p.val.val,p.val.property,?_⟩
    intro hz
    have hn := CirclePhaseSlice.sliceSet_subset_chartSet
      (innerSL ℂ (u+(w x).center.val.2)) p.property
    exact hn (by rw [hz,map_zero])
  classical
  let lift : openLocus (u := u) act hc → N := fun y =>
    if hy : y.val ∈ (w x).chart.source then RegularAmbientQuotientMap.inclusion S u (r y hy)
    else RegularAmbientQuotientMap.inclusion S u (r x (w x).covers)
  let ext : EuclideanSpace ℝ (Fin (2*k-1).toNat) → P × E := fun v =>
    parametrization (w x).data.chart ((0,0),η) (cD.symm v)
  have hg : ContDiffAt ℝ ∞ ext (t x) := by
    have hp := (contDiffOn_parametrization (w x).data.chart (w x).data.inverse_smooth ((0,0),η)).contDiffAt
      ((isOpen_parameterDomain (w x).data.chart ((0,0),η)).mem_nhds (hd x (w x).covers))
    have hp' : ContDiffAt ℝ ∞ (parametrization (w x).data.chart ((0,0),η)) (cD.symm (t x)) := by
      rwa [he]
    exact hp'.comp (t x) cD.symm.contDiff.contDiffAt
  have hlift : ContMDiffAt 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))
      𝓘(ℝ,P × E) ∞ (fun y => (lift y).val) x := by
    apply ChartAmbientSmoothFunction.contMDiffAt_of_extension
      (I := 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))) t
      (chart_mem_maximalAtlas x) x (mem_chart_source _ x) _ ext hg
    filter_upwards [((w x).chart.open_source.preimage continuous_subtype_val).mem_nhds (w x).covers] with y hy
    change y.val ∈ (w x).chart.source at hy
    change (lift y).val=parametrization (w x).data.chart ((0,0),η) (cD.symm (t y))
    rw [he]
    simp only [lift,dite_eq_left hy]
    rfl
  have hproj := PhysicalAmbientProjectionSmooth.projection_contMDiffAt N u
    (NonzeroPhysicalConfiguration.invariant u) hcN (NonzeroPhysicalConfiguration.action_formula u)
    (NonzeroPhysicalConfiguration.isOpen_configuration u) l₀ h₀ wN lift x hlift
  apply hproj.congr_of_eventuallyEq
  filter_upwards [((w x).chart.open_source.preimage continuous_subtype_val).mem_nhds (w x).covers] with y hy
  change y.val ∈ (w x).chart.source at hy
  have hr : e (projection (r y hy))=y := by
    apply Subtype.ext
    change projection (parameterSlice (w x).data η ⟨(w x).chart y.val,hd y hy⟩).val=y.val
    exact ((w x).spec.2.2.2 ⟨(w x).chart y.val,hd y hy⟩).symm.trans ((w x).chart.left_inv hy)
  have hm := RegularAmbientQuotientMap.map_projection S u hS ha (r y hy)
  rw [hr] at hm
  simpa only [lift,dite_eq_left hy] using hm

end IndexTheory.Index.RegularAmbientQuotientSmooth
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.RegularAmbientQuotientSmooth.contMDiff_map
#print axioms IndexTheory.Index.RegularAmbientQuotientSmooth.contMDiff_map
#lint- only unusedArguments simpNF synTaut
