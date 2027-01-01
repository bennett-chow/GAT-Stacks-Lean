import IndexTheory.Index.ReducibleHalfspaceCharts
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleCenteredHalfspaces
open Set Filter Topology Metric
open SplitSubmersionLevelSet EquivariantRadialRegularity EquivariantRadiusPhaseChart
open ReducibleRadialCharts ReducibleHalfspaceCharts ReducibleBlockSplitting ReducibleEquationRecenter
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Actual Hermitian phase-centered halfspace chart data. -/
def CenteredHalfspaceChartData (f : P × E → F × Z) (R : (F × Z) →L[ℝ] P × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z)) : Prop :=
    let A0 := fderiv ℝ f 0
    let proj := kernelProjection A0 R hR
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : A0.ker → P × E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0=0 ∧
      (∀ v ∈ ball 0 ε, f (φ v)=0 ∧ proj (φ v)=v) ∧
      ∀ v ∈ ball 0 ε, v≠0 →
      let ℓ := innerSL ℂ (φ v).2
      (φ v).2≠0 ∧ 0 < (ℓ (φ v).2).re ∧ RegularPhaseSlice.phaseFunctional ℓ (φ v)=0 ∧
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

/-- Actual positive Hermitian phase choice centers every supplied local chart
on phase zero, once the actual kernel projection detects a nonzero spinor. -/
theorem centered_of_halfspaces
    (f : P × E → F × Z) (R : (F × Z) →L[ℝ] P × E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (h : HalfspaceChartData f R hR)
    (hnz : ∀ x : P × E, kernelProjection (fderiv ℝ f 0) R hR x≠0 → x.2≠0) :
    CenteredHalfspaceChartData f R hR := by
  unfold HalfspaceChartData at h
  unfold CenteredHalfspaceChartData
  obtain ⟨ε,hε,φ,hφ,hφ0,hval,hcharts⟩ := h
  refine ⟨ε,hε,φ,hφ,hφ0,hval,?_⟩
  intro v hv hn
  have hs : (φ v).2≠0 := hnz (φ v) (by rw [(hval v hv).2];exact hn)
  have hpos : 0 < ((innerSL ℂ (φ v).2) (φ v).2).re :=
    (re_inner_self_pos (𝕜 := ℂ)).mpr hs
  have hphase : RegularPhaseSlice.phaseFunctional (innerSL ℂ (φ v).2) (φ v)=0 :=
    inner_self_im (𝕜 := ℂ) (φ v).2
  exact ⟨hs,hpos,hphase,hcharts v hv hn (innerSL ℂ (φ v).2) hpos⟩

variable [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- The actual block projection vanishes on zero-spinor configurations; this
uses the genuine left curvature inverse and no nonlinear regularity premise. -/
theorem projection_zero_of_spinor_zero
    (D : E →L[ℂ] F) (hD : Function.Surjective D)
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (A : (P × E) →L[ℝ] F × Z) (hA : A=block D L)
    (hR : A.comp (rightInverse D hD T3)=ContinuousLinearMap.id ℝ (F × Z))
    (x : P × E) (hx : x.2=0) :
    kernelProjection A (rightInverse D hD T3) hR x=0 := by
  subst A
  apply Subtype.ext
  change x-rightInverse D hD T3 (block D L x)=0
  apply Prod.ext
  · change x.1-(-T3 (-L x.1))=0
    rw [map_neg,neg_neg]
    have hi := congrArg (fun B : P →L[ℝ] P => B x.1) hl
    change T3 (L x.1)=x.1 at hi
    rw [hi,sub_self]
  · change x.2-spinorInverse D hD (D x.2)=0
    rw [hx,map_zero,map_zero,sub_self]

variable [CompleteSpace P]

/-- Construct actual halfspace charts with a canonical positive phase choice
and phase-zero center at every nonzero graph point. -/
theorem exists_centered_halfspaces
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p)) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
      CenteredHalfspaceChartData f R hR := by
  dsimp only
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  obtain ⟨hR,hcharts⟩ := ReducibleRadialCharts.exists_radius_phase_charts
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD
  have hA := (equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη).2.2.1
  refine ⟨hR,centered_of_halfspaces f R hR
    (halfspaces_of_radius_charts f R hR hcharts) ?_⟩
  intro x hn hz
  exact hn (projection_zero_of_spinor_zero (D p) hD L T3 hl
    (fderiv ℝ f 0) hA hR x hz)
end IndexTheory.Index.ReducibleCenteredHalfspaces
#lint- only unusedArguments simpNF synTaut
