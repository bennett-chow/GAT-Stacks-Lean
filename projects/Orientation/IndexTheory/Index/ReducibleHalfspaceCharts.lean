import IndexTheory.Index.ReducibleRadialCharts
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleHalfspaceCharts
open Set Filter Topology Metric
open SplitSubmersionLevelSet EquivariantRadialRegularity EquivariantRadiusPhaseChart
open ReducibleRadialCharts
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual local halfspace model produced by genuine radius/phase coordinates. -/
def HalfspaceChartData (f : P × E → F × Z) (R : (F × Z) →L[ℝ] P × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z)) : Prop :=
    let A0 := fderiv ℝ f 0
    let proj := kernelProjection A0 R hR
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : A0.ker → P × E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0=0 ∧
      (∀ v ∈ ball 0 ε, f (φ v)=0 ∧ proj (φ v)=v) ∧
      ∀ v ∈ ball 0 ε, v≠0 → ∀ ℓ : E →L[ℂ] ℂ, 0 < (ℓ (φ v).2).re →
      let J := radiusPhaseEquation f ℓ proj (‖v‖ ^ 2)
      let A := fderiv ℝ J (φ v)
      ∃ S : (((F × Z) × ℝ) × ℝ) →L[ℝ] P × E,
        ∃ hS : A.comp S=ContinuousLinearMap.id ℝ (((F × Z) × ℝ) × ℝ),
        ∃ e : OpenPartialHomeomorph (P × E) (A.ker × (((F × Z) × ℝ) × ℝ)),
          (e : (P × E) → A.ker × (((F × Z) × ℝ) × ℝ))=coordinateMap A S hS J ∧
          φ v ∈ e.source ∧ e.source ⊆ {y | 0 < (ℓ y.2).re} ∧
          ContDiffOn ℝ ∞ e.symm e.target ∧
          Nonempty
            ({x : P × E // x ∈ e.source ∧ f x=0 ∧
                RegularPhaseSlice.phaseFunctional ℓ x=0 ∧ ‖v‖^2 ≤ radiusSq proj x} ≃ₜ
              {w : A.ker × ℝ // (w.1,((0,0),w.2)) ∈ e.target ∧ 0 ≤ w.2})

/-- Turn the actual smooth inverse chart into an honest local halfspace
homeomorphism on equation zero, phase zero and the retained exterior radius.
This does not postulate a global manifold-with-boundary atlas. -/
theorem halfspaces_of_radius_charts
    (f : P × E → F × Z) (R : (F × Z) →L[ℝ] P × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (h : RadiusChartData f R hR) : HalfspaceChartData f R hR := by
  unfold RadiusChartData at h
  unfold HalfspaceChartData
  obtain ⟨ε,hε,φ,hφ,hφ0,hval,hcharts⟩ := h
  refine ⟨ε,hε,φ,hφ,hφ0,hval,?_⟩
  intro v hv hn ℓ hpos
  obtain ⟨S,hS,e,he,hxe,hes,hei⟩ := hcharts v hv hn ℓ hpos
  exact ⟨S,hS,e,he,hxe,hes,hei,⟨radiusHalfspaceHomeomorph e he⟩⟩

/-- Apply the actual halfspace consumer without assuming an initial derivative
split: that split and radius chart have already been constructed upstream. -/
theorem exists_halfspace_charts (f : P × E → F × Z) (R : (F × Z) →L[ℝ] P × E)
    (h : ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
      RadiusChartData f R hR) :
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
      HalfspaceChartData f R hR := by
  obtain ⟨hR,hh⟩ := h
  exact ⟨hR,halfspaces_of_radius_charts f R hR hh⟩
end IndexTheory.Index.ReducibleHalfspaceCharts
#lint- only unusedArguments simpNF synTaut
