import IndexTheory.Index.ReducibleProjectiveLink
import IndexTheory.Index.EquivariantRadiusPhaseChart
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ReducibleRadialCharts
open Set Filter Topology Metric
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantRadialRegularity EquivariantRadiusPhaseChart
open scoped ContDiff

/-- Realify the genuine complex inner product while retaining the explicitly
supplied compatible real scalar action and the original norm. -/
@[instance_reducible] def compatibleRealInner (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] :
    InnerProductSpace ℝ E where
  toNormedSpace := inferInstance
  inner x y := (inner ℂ x y).re
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x
  conj_inner_symm x y := by
    change (inner ℂ y x).re=(inner ℂ x y).re
    exact inner_re_symm (𝕜 := ℂ) y x
  add_left := by intro x y z; simp only [inner_add_left,Complex.add_re]
  smul_left := by
    intro x y r
    have hs : (r : ℂ) • x=r • x := IsScalarTower.algebraMap_smul ℂ r x
    rw [← hs,inner_smul_left]
    simp

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The exact local equation/phase/radius chart conclusion on the original carriers. -/
def RadiusChartData (f : P × E → F × Z) (R : (F × Z) →L[ℝ] P × E)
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
          ContDiffOn ℝ ∞ e.symm e.target

/-- Genuine local smooth coordinates simultaneously resolve the nonlinear SW
equation, positive phase and kernel radius. Nearby right inverses are outputs
of the actual IFT; no nearby regularity or invariant chart is postulated. -/
theorem exists_radius_phase_charts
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
      RadiusChartData f R hR := by
  dsimp only
  let f := equation G f1 p u η
  let R := rightInverse (D p) hD T3
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z) := by
    change (fderiv ℝ (equation G f1 p u η) 0).comp R=_
    rw [ha.2.2.1]
    exact comp_rightInverse (D p) hD L T3 hr
  let eK : (D p).ker ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker :=
    (kernelEquiv (D p) L T3 hl).trans
      (LinearIsometryEquiv.ofEq (block (D p) L).ker (fderiv ℝ f 0).ker
        (congrArg (fun A : (P × E) →L[ℝ] F × Z => A.ker) ha.2.2.1.symm))
  let : InnerProductSpace ℝ (D p).ker := compatibleRealInner (D p).ker
  have hc := exists_IFT_radius_phase_charts_of_initial_split eK.symm
    (s := Set.univ) isOpen_univ ha.1.contDiffOn (Set.mem_univ _) ha.2.1 R hR
    (fixedFirst P E) (fixedSecond F Z) (fun _ _ => rfl) ha.2.2.2
    (rightInverse_circle (D p) hD T3)
  refine ⟨hR,?_⟩
  unfold RadiusChartData
  obtain ⟨ε,hε,φ,hφ,hzeroφ,hval,hcharts⟩ := hc
  refine ⟨ε,hε,φ,hφ,hzeroφ,(fun v hv => (hval v hv).2),?_⟩
  intro v hv hn ℓ hpos
  obtain ⟨S,hS,e,he,hxe,hes,hei⟩ := hcharts v hv hn ℓ hpos
  exact ⟨S,hS,e,he,hxe,(fun y hy => (hes hy).2),hei⟩
end IndexTheory.Index.ReducibleRadialCharts
#lint- only unusedArguments simpNF synTaut
