import IndexTheory.Index.RegularFiberIFT
import IndexTheory.Index.UniversalPhaseSplit4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PositivePhaseFiberChart
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet UniversalPhaseSlice4 UniversalPhaseSplit4

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The chart level really is the original positive physical phase slice and
original curvature fiber, provided the chart source retains phase positivity.
This identifies actual subtype topologies, with no reverse regularity assertion. -/
def phaseFiberHomeomorph
    {f : P × E → F} {g : P × E → Z} (u ψ0 : E) (η : Z)
    {D : (P × E) →L[ℝ] (F × ℝ) × Z} {R : ((F × ℝ) × Z) →L[ℝ] P × E}
    {hR : D.comp R = ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
    (e : OpenPartialHomeomorph (P × E) (D.ker × ((F × ℝ) × Z)))
    (he : (e : (P × E) → D.ker × ((F × ℝ) × Z)) =
      coordinateMap D R hR (fun x => (jointEquation f u ψ0 x,g x)))
    (hpositive : e.source ⊆ {x : P × E | 0 < ((innerSL ℂ ψ0) (u+x.2)).re}) :
    {x : P × E // x ∈ e.source ∧ x ∈ phaseSliceSet f u (innerSL ℂ ψ0) ∧ g x=η} ≃ₜ
      parameterDomain e ((0,0),η) := by
  have hset :
      {x : P × E | x ∈ e.source ∧ x ∈ phaseSliceSet f u (innerSL ℂ ψ0) ∧ g x=η} =
      {x : P × E | x ∈ e.source ∧ jointEquation f u ψ0 x=(0,0) ∧ g x=η} := by
    ext x
    constructor
    · rintro ⟨hx,hphase,hg⟩
      exact ⟨hx,Prod.ext hphase.1 hphase.2.1,hg⟩
    · rintro ⟨hx,hjoint,hg⟩
      exact ⟨hx,⟨congrArg Prod.fst hjoint,congrArg Prod.snd hjoint,hpositive hx⟩,hg⟩
  exact (Homeomorph.setCongr hset).trans
    (RegularFiberIFT.jointLevelSetHomeomorph e he ((0,0),η))


/-- A regular positive phase point has an actual finite-dimensional chart of
its original phase-and-curvature fiber. The equation level is explicitly zero,
and positivity is kept in the chart source. -/
theorem exists_positive_phase_fiber_chart [CompleteSpace (P × E)]
    {f : P × E → F} {g : P × E → Z} (u ψ0 : E)
    (hJ : ContDiff ℝ ∞ (jointEquation f u ψ0)) (hg : ContDiff ℝ ∞ g)
    {a : P × E} (ha : a ∈ phaseSliceSet f u (innerSL ℂ ψ0))
    (R0 : (F × ℝ) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (jointEquation f u ψ0) a).comp R0 =
      ContinuousLinearMap.id ℝ (F × ℝ))
    (hK : ((fderiv ℝ g a).comp (fderiv ℝ (jointEquation f u ψ0) a).ker.subtypeL).IsFredholm)
    (honto : Function.Surjective
      ((fderiv ℝ g a).comp (fderiv ℝ (jointEquation f u ψ0) a).ker.subtypeL)) :
    let J := jointEquation f u ψ0
    let G := fun x => (J x,g x)
    let D := fderiv ℝ G a
    ∃ R : ((F × ℝ) × Z) →L[ℝ] P × E,
    ∃ hR : D.comp R=ContinuousLinearMap.id ℝ ((F × ℝ) × Z),
      FiniteDimensional ℝ D.ker ∧
      (Module.finrank ℝ D.ker : ℤ)=
        ((fderiv ℝ g a).comp (fderiv ℝ J a).ker.subtypeL).toLinearMap.index ∧
      ∃ e : OpenPartialHomeomorph (P × E) (D.ker × ((F × ℝ) × Z)),
        (e : (P × E) → D.ker × ((F × ℝ) × Z))=coordinateMap D R hR G ∧
        a ∈ e.source ∧
        e.source ⊆ {x | 0 < ((innerSL ℂ ψ0) (u+x.2)).re} ∧
        ContDiffOn ℝ ∞ e.symm e.target ∧
        IsOpen (parameterDomain e ((0,0),g a)) ∧
        kernelProjection D R hR a ∈ parameterDomain e ((0,0),g a) ∧
        ContDiffOn ℝ ∞ (parametrization e ((0,0),g a))
          (parameterDomain e ((0,0),g a)) ∧
        Nonempty ({x : P × E // x ∈ e.source ∧
          x ∈ phaseSliceSet f u (innerSL ℂ ψ0) ∧ g x=g a} ≃ₜ
          parameterDomain e ((0,0),g a)) ∧
        (∀ v ∈ parameterDomain e ((0,0),g a),
          parametrization e ((0,0),g a) v ∈ phaseSliceSet f u (innerSL ℂ ψ0) ∧
          g (parametrization e ((0,0),g a) v)=g a ∧
          kernelProjection D R hR (parametrization e ((0,0),g a) v)=v) ∧
        (∀ x ∈ e.source, x ∈ phaseSliceSet f u (innerSL ℂ ψ0) → g x=g a →
          kernelProjection D R hR x ∈ parameterDomain e ((0,0),g a) ∧
          parametrization e ((0,0),g a) (kernelProjection D R hR x)=x) := by
  let J := jointEquation f u ψ0
  have hzero : J a=(0,0) := Prod.ext ha.1 ha.2.1
  have hopen : IsOpen {x : P × E | 0 < ((innerSL ℂ ψ0) (u+x.2)).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp
      ((innerSL ℂ ψ0).continuous.comp (continuous_const.add continuous_snd)))
  obtain ⟨R,hR,hfinite,hdim,e,he,hae,hpos,hei,ho,hbase,hparam,hhome,hout,hin⟩ :=
    RegularFiberIFT.exists_regular_fiber_chart hopen hJ.contDiffOn hg.contDiffOn
      ha.2.2 R0 hR0 hK honto
  change IsOpen (parameterDomain e (J a,g a)) at ho
  change kernelProjection _ R hR a ∈ parameterDomain e (J a,g a) at hbase
  change ContDiffOn ℝ ∞ (parametrization e (J a,g a)) (parameterDomain e (J a,g a)) at hparam
  change ∀ v ∈ parameterDomain e (J a,g a),
    J (parametrization e (J a,g a) v)=J a ∧
      g (parametrization e (J a,g a) v)=g a ∧
      kernelProjection _ R hR (parametrization e (J a,g a) v)=v at hout
  change ∀ x ∈ e.source, J x=J a → g x=g a →
    kernelProjection _ R hR x ∈ parameterDomain e (J a,g a) ∧
      parametrization e (J a,g a) (kernelProjection _ R hR x)=x at hin
  rw [hzero] at ho hbase hparam hout hin
  refine ⟨R,hR,hfinite,hdim,e,he,hae,hpos,hei,ho,hbase,hparam,
    ⟨phaseFiberHomeomorph u ψ0 (g a) e he hpos⟩,?_,?_⟩
  · intro v hv
    have hp := hout v hv
    exact ⟨⟨congrArg Prod.fst hp.1,congrArg Prod.snd hp.1,hpos (e.map_target hv)⟩,
      hp.2⟩
  · intro x hx hphase hcurv
    exact hin x hx (Prod.ext hphase.1 hphase.2.1) hcurv

end IndexTheory.Index.PositivePhaseFiberChart
#lint- only unusedArguments simpNF synTaut
