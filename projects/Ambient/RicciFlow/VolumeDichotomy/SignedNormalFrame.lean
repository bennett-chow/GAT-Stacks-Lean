import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionOperator
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

/-! # A differentiation frame for the vector rough Laplacian -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] in
/-- Smooth orthonormal differentiation frame at the center, indexed by four slots. -/
def signedDifferentiationFrame (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) (i : Fin 4) : SmoothTangentField (I := I) (M := M) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact ⟨smoothOrthoFrame g x (finCongr hdim.symm i), smoothOrthoFrame_smooth g x _⟩

omit [I.Boundaryless] in
theorem signedDifferentiationFrame_orthonormal (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) (i j : Fin 4) :
    g.inner x (signedDifferentiationFrame g hdim x i x) (signedDifferentiationFrame g hdim x j x) =
      if i = j then 1 else 0 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  simpa [signedDifferentiationFrame] using
    smoothOrthoFrame_orthonormal_at_center g x (finCongr hdim.symm i) (finCongr hdim.symm j)

omit [I.Boundaryless] in
theorem signed_normalDrift_eq_connLaplacian_sub (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (x : M)
    (V : ∀ y : M, TangentSpace I y) :
    normalDriftInFrame g f V (signedDifferentiationFrame g hdim x) x =
      connLaplacianVector g V x - metricCov g V x (gradFun g f x) := by
  unfold normalDriftInFrame connLaplacianVector localConnLapVector
  congr 1
  let B := smoothOrthoFrame g x
  exact (finCongr hdim.symm).sum_comp (fun i =>
    metricCov g (fun y => metricCov g V y (B i y)) x (B i x) -
      metricCov g V x (metricCov g (B i) x (B i x)))

/-- The weighted rough operator depends only on a smooth germ of its argument. -/
theorem normalDriftInFrame_eq_smooth_germ (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (x : M) (ν : SmoothTangentField (I := I) (M := M)) (V : ∀ y : M, TangentSpace I y)
    (hv : (fun y => ν y) =ᶠ[𝓝 x] V) :
    normalDriftInFrame g f (fun y => ν y) e x = normalDriftInFrame g f V e x := by
  have hcov {y : M} (h : (fun z => ν z) =ᶠ[𝓝 y] V) :
      metricCov g (fun z => ν z) y = metricCov g V y := by
    have he : (T% (fun z => ν z)) =ᶠ[𝓝 y] (T% V) := by
      filter_upwards [h] with z hz
      simp only [hz]
    exact (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ν.mdifferentiableAt (ν.mdifferentiableAt.congr_of_eventuallyEq he.symm) univ_mem h
  have h₂ (i : Fin 4) : metricCov g (fun y => metricCov g (fun z => ν z) y (e i y)) x =
      metricCov g (fun y => metricCov g V y (e i y)) x := by
    let W : SmoothTangentField (I := I) (M := M) :=
      ⟨_, covApply_contMDiff (cov := LeviCivita g) (e i).contMDiff ν.contMDiff⟩
    have h : (fun y => W y) =ᶠ[𝓝 x] fun y => metricCov g V y (e i y) := by
      filter_upwards [hv.eventuallyEq_nhds] with y hy
      exact DFunLike.congr_fun (hcov hy) _
    have he : (T% (fun y => W y)) =ᶠ[𝓝 x] (T% (fun y => metricCov g V y (e i y))) := by
      filter_upwards [h] with y hy
      simp only [hy]
    exact (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      W.mdifferentiableAt (W.mdifferentiableAt.congr_of_eventuallyEq he.symm) univ_mem h
  simp only [normalDriftInFrame,h₂,hcov hv]

end RicciFlow.VolumeDichotomy
