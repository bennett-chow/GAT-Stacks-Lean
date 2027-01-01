import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionOperator
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! # Differentiating a vector normalized to unit length -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private def scaledField (r : C^∞⟮I, M; ℝ⟯) (U : SmoothTangentField (I := I) (M := M)) :
    SmoothTangentField (I := I) (M := M) :=
  ⟨fun y => r y • U y, r.contMDiff.smul_section U.contMDiff⟩

private def fieldDerivative (g : SmoothRiemannianMetric I M)
    (X V : SmoothTangentField (I := I) (M := M)) : SmoothTangentField (I := I) (M := M) :=
  ⟨fun y => metricCov g (fun z => V z) y (X y),
    covApply_contMDiff (cov := LeviCivita g) X.contMDiff V.contMDiff⟩

private def scalarDerivative (r : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => mvfderiv I r y (X y), tangentSectionAction_contMDiff X r.contMDiff⟩

omit [I.Boundaryless] [T2Space M] in
private theorem cov_scaled (g : SmoothRiemannianMetric I M)
    (r : C^∞⟮I, M; ℝ⟯) (U : SmoothTangentField (I := I) (M := M)) (x : M) (v : TangentSpace I x) :
    metricCov g (fun y => scaledField r U y) x v =
      r x • metricCov g (fun y => U y) x v + mvfderiv I r x v • U x := by
  have he := congrArg (fun L => L v) ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz
    (σ := fun y => U y) (g := (r : M → ℝ)) (U.contMDiff.mdifferentiableAt (by simp))
    (r.contMDiff.mdifferentiableAt (by simp)))
  exact he

omit [I.Boundaryless] [T2Space M] in
private theorem cov_germ (g : SmoothRiemannianMetric I M)
    {U V : SmoothTangentField (I := I) (M := M)} {x : M}
    (hc : (fun y => U y) =ᶠ[𝓝 x] fun y => V y) (w : TangentSpace I x) :
    metricCov g (fun y => U y) x w = metricCov g (fun y => V y) x w :=
  congrArg (fun L => L w) ((LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (U.contMDiff.mdifferentiableAt (by simp)) (V.contMDiff.mdifferentiableAt (by simp))
    univ_mem hc)

private theorem second_product (g : SmoothRiemannianMetric I M) (r : C^∞⟮I, M; ℝ⟯)
    (G ν X : SmoothTangentField (I := I) (M := M)) {x : M}
    (he : (fun y => G y) =ᶠ[𝓝 x] fun y => r y • ν y) (w : TangentSpace I x)
    (hw : g.inner x (ν x) w = 0) :
    g.inner x (metricCov g (fun y => fieldDerivative g X G y) x (X x)) w =
      r x * g.inner x (metricCov g (fun y => fieldDerivative g X ν y) x (X x)) w +
        2 * mvfderiv I r x (X x) * g.inner x (fieldDerivative g X ν x) w := by
  let dr := scalarDerivative r X
  let V := fieldDerivative g X ν
  let U := scaledField r V
  let Z := scaledField dr ν
  have hlocal : (fun y => fieldDerivative g X G y) =ᶠ[𝓝 x] fun y => (U+Z) y := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    exact (cov_germ g (V := scaledField r ν) hy (X y)).trans (cov_scaled g r ν y (X y))
  rw [cov_germ g hlocal]
  have ha := congrArg (fun L => L (X x)) ((LeviCivita g).isCovariantDerivativeOnUniv.add
    (σ := fun y => U y) (σ' := fun y => Z y)
    (U.contMDiff.mdifferentiableAt (by simp)) (Z.contMDiff.mdifferentiableAt (by simp)))
  change metricCov g (fun y => (U+Z) y) x (X x) =
    metricCov g (fun y => U y) x (X x) + metricCov g (fun y => Z y) x (X x) at ha
  rw [ha,cov_scaled g r V,cov_scaled g dr ν]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hw,mul_zero,add_zero]
  change _ + _ + mvfderiv I r x (X x) * g.inner x (fieldDerivative g X ν x) w = _
  ring

/-- Horizontal part of the rough product rule for the normalization G=rν.
It holds in any differentiation frame and its drift term may be tested at any weight. -/
theorem normal_drift_horizontal_product (g : SmoothRiemannianMetric I M)
    (f r : C^∞⟮I, M; ℝ⟯) (G ν : SmoothTangentField (I := I) (M := M))
    (e : Fin 4 → SmoothTangentField (I := I) (M := M)) {x : M}
    (he : (fun y => G y) =ᶠ[𝓝 x] fun y => r y • ν y) (w : TangentSpace I x)
    (hw : g.inner x (ν x) w = 0) :
    g.inner x (normalDriftInFrame g f (fun y => G y) e x) w =
      r x * g.inner x (normalDriftInFrame g f (fun y => ν y) e x) w +
      2 * ∑ i, mvfderiv I r x (e i x) * g.inner x (metricCov g (fun y => ν y) x (e i x)) w := by
  have h₁ (v : TangentSpace I x) :
      g.inner x (metricCov g (fun y => G y) x v) w =
        r x * g.inner x (metricCov g (fun y => ν y) x v) w := by
    rw [cov_germ g (V := scaledField r ν) he,cov_scaled]
    simp [hw]
  unfold normalDriftInFrame
  simp only [map_sub, sub_apply, map_sum, sum_apply]
  simp_rw [h₁]
  have h₂ (i : Fin 4) := second_product g r G ν (e i) he w hw
  change ∀ i, g.inner x (metricCov g (fun y => metricCov g (fun z => G z) y (e i y)) x (e i x)) w =
    r x * g.inner x (metricCov g (fun y => metricCov g (fun z => ν z) y (e i y)) x (e i x)) w +
    2 * mvfderiv I r x (e i x) * g.inner x (metricCov g (fun y => ν y) x (e i x)) w at h₂
  simp only [h₂,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

end RicciFlow.VolumeDichotomy
