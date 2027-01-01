import IndexTheory.Index.SameWitnessOriginalSphere
import IndexTheory.Index.RetainedHopfLine

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.SameWitnessHopfConsumer
open Set Metric Topology
open OriginalProductCircleAction ReducibleEquationRecenter SplitSubmersionLevelSet
open RecenterSolutionQuotient RetainedPhysicalQuotient EquivariantRadialLink LocalGraphExcision
open IndexTheory.Donaldson.ComplexProjectiveLink (UnitSphere)
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W] [FiniteDimensional ℂ W]

/-- The SAME already selected original retained witness supplies the actual
sphere map, its entire-frontier range, and the genuine weight-one line extension
with dual-Hopf restriction. No second graph, region, or assumed line is selected. -/
theorem export_extension
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H : OriginalSameGraphRetainedContract.Data (W := W) G f1 p u η R hR heq hs)
    (hf : DifferentiableAt ℝ (equation G f1 p u η) 0)
    (hReq : ∀ z y, R (fixedSecond F Z z y)=fixedFirst P E z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ (equation G f1 p u η) 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : P × E)=fixedFirst P E z (eK v)) :
    let ε := H.choose
    let δ := H.choose_spec.2.choose
    let f := equation G f1 p u η
    let π := kernelProjection (fderiv ℝ f 0) R hR
    let S₀ := {x | G x=0 ∧ f1 x=η}
    ∀ r : ℝ, ∀ hr : 0<r, ∀ hrε : r<ε,
    let T := solutionHomeomorph G f1 p u η '' exterior f π δ r
    let hret := H.choose_spec.2.choose_spec.2.choose_spec.2 r hr hrε
    ∃ h : C(UnitSphere W,ambientRetained T), Function.Injective h ∧
      ∃ hmap : ∀ (z : Circle) x, (h (z • x)).val=UniversalCircle4.shiftCircle u z (h x).val,
      range h={x : ambientRetained T | retainedInclusion T x ∈ frontier T} ∧
      RetainedHopfLine.Witness S₀ u hs T hret.1 hret.2.2.2.2.1 h hmap := by
  dsimp only
  intro r hr hrε
  let hw := H.choose_spec.2.choose_spec.2.choose_spec.1
  obtain ⟨h,hinj,hmap,hrange⟩ := SameWitnessOriginalSphere.exists_original_sphere_map
    G f1 p u η R hR heq hw hf hReq eK hweight hr hrε
  let hret := H.choose_spec.2.choose_spec.2.choose_spec.2 r hr hrε
  refine ⟨h,hinj,hmap,hrange,?_⟩
  exact RetainedHopfLine.exists_extension _ u hs _ hret.2.1 hret.1 hret.2.2.2.2.1 h hinj hmap hrange

end IndexTheory.Index.SameWitnessHopfConsumer
#lint- only unusedArguments simpNF synTaut
