import RicciFlow.VolumeDichotomy.SignedBandRadialBounds
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! # The weighted rough Laplacian of the soliton potential gradient -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The weighted vector Laplacian of the potential gradient is exactly −σ/2 times that
gradient. The pointwise identity uses Bochner commutation and the differentiated soliton trace. -/
theorem potential_gradient_drift_inner {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {σ : ℝ} (hn : gradientRicciSoliton g f σ) [NeZero (Module.finrank ℝ E)]
    (x : M) (w : TangentSpace I x) :
    let G := gradFun g (f : M → ℝ)
    g.inner x (connLaplacianVector g G x - metricCov g G x (G x)) w =
      -(σ/2) * g.inner x (G x) w := by
  let G := gradFun g (f : M → ℝ)
  have htr : (ΔG g f : M → ℝ) = fun y => (Module.finrank ℝ E : ℝ)*σ/2 - metricScalarAt g y := by
    funext y
    linarith [gradientRicciSoliton_trace hn y]
  have hcomm := heartOfBochnerInner_holds g f.contMDiff x w
  have hmap : (⟨(f : M → ℝ), f.contMDiff⟩ : C^∞⟮I, M; ℝ⟯) = f := rfl
  rw [hmap, inner_ricciSharp, inner_gradFun, htr] at hcomm
  have hder := Tensor.RicciIdentity.mvfderiv_sub_at w
    (mdifferentiableAt_const (c := (Module.finrank ℝ E : ℝ)*σ/2))
    ((metricScalar_smooth g x).mdifferentiableAt (by simp))
  have hs := gradientRicciSoliton_differential_scalar hn x w
  rw [differential1FormFun_apply_eq_mvfderiv] at hs
  have hh := hn x (G x) w
  rw [hessFun_eq_cov_grad g f.contMDiff] at hh
  change g.inner x (connLaplacianVector g G x - metricCov g G x (G x)) w = _
  rw [map_sub,sub_apply]
  change g.inner x (connLaplacianVector g G x) w =
    mvfderiv I (fun y => (Module.finrank ℝ E : ℝ)*σ/2 - metricScalarAt g y) x w +
      ricciTensor g x (G x) w at hcomm
  simp only [mvfderiv_const,zero_apply,zero_sub] at hder
  change _ + g.inner x (metricCov g G x (G x)) w = _ at hh
  dsimp only [G] at *
  linarith

end RicciFlow.VolumeDichotomy
