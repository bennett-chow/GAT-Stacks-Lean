/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates

/-! Expressing the geometric Laplacian through fixed global vector fields
which agree locally with a coordinate frame. This keeps metric dependence
in scalar coefficients and will permit fixed-space operator realizations. -/

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private theorem action_eq_partial (p : M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {x : M} (hx : x ∈ (chartAt H p).source) (i : Fin (Module.finrank ℝ E))
    (hX : X x = chartBasisVecFiber (I := I) p i x) :
    tangentSectionAction X u x = partialDeriv i (scalarOnE (I := I) p u)
      (extChartAt I p x) := by
  rw [tangentSectionAction_def, hX]
  apply mfderiv_chartBasisVecFiber p hu hx
  rw [(isOpen_extChartAt_target p).interior_eq]
  exact (extChartAt I p).map_source (by simpa only [extChartAt_source] using hx)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private theorem iteratedPartial_eq_actions (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {x : M} (hx : x ∈ (chartAt H p).source)
    (hX : ∀ᶠ y in 𝓝 x, ∀ i, X i y = chartBasisVecFiber (I := I) p i y)
    (i j : Fin (Module.finrank ℝ E)) :
    chartIteratedPartialDeriv (I := I) p u i j (extChartAt I p x) =
      tangentSectionAction (X i) (tangentSectionAction (X j) u) x := by
  have hz : extChartAt I p x ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source (by simpa only [extChartAt_source] using hx)
  have hs : Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p x)) (𝓝 x) := by
    have h := (continuousOn_extChartAt_symm p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
    have ht := h.tendsto
    rw [(extChartAt I p).left_inv
      (show x ∈ (extChartAt I p).source by simpa only [extChartAt_source] using hx)] at ht
    exact ht
  have he : (scalarOnE (I := I) p (tangentSectionAction (X j) u)) =ᶠ[𝓝 (extChartAt I p x)]
      partialDeriv j (scalarOnE (I := I) p u) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz, hs.eventually hX]
      with z hzt hXz
    have hsource : (extChartAt I p).symm z ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I p).map_target hzt
    have h := action_eq_partial p (X j) hu hsource j (hXz j)
    rw [(extChartAt I p).right_inv hzt] at h
    exact h
  rw [action_eq_partial p (X i) (tangentSectionAction_contMDiff (X j) hu) hx i
    (mem_of_mem_nhds hX i)]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E i)) he.fderiv_eq).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- On a neighborhood where fixed smooth fields equal the coordinate frame,
the actual Laplacian is a second-order expression in their actions. Only the
inverse metric and Christoffel coefficients depend on the metric. -/
theorem laplacian_eq_chartDirectional (g : SmoothRiemannianMetric I M) (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {x : M} (hx : x ∈ (chartAt H p).source)
    (hX : ∀ᶠ y in 𝓝 x, ∀ i, X i y = chartBasisVecFiber (I := I) p i y) :
    laplacian (LeviCivita g) g u x =
      ∑ i, ∑ j, chartInvGramMatrix g p x i j *
        (tangentSectionAction (X i) (tangentSectionAction (X j) u) x -
          ∑ l, chartChristoffel g p i j l (extChartAt I p x) *
            tangentSectionAction (X l) u x) := by
  rw [laplacian_eq_chart_hessian_trace g p hu hx]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [chartHessianTensor_def, iteratedPartial_eq_actions p X hu hx hX i j]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [action_eq_partial p (X l) hu hx l (mem_of_mem_nhds hX l)]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
/-- The same fixed coordinate fields express the gradient pairing, so a
weighted Laplacian also keeps its metric dependence in scalar coefficients. -/
theorem inner_gradFun_eq_chartDirectional (g : SmoothRiemannianMetric I M) (p : M)
    (X : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∈ (chartAt H p).source)
    (hX : ∀ i, X i x = chartBasisVecFiber (I := I) p i x) :
    g.inner x (gradFun g f x) (gradFun g u x) =
      ∑ i, ∑ j, chartInvGramMatrix g p x i j *
        tangentSectionAction (X i) f x * tangentSectionAction (X j) u x := by
  have hb : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hz : extChartAt I p x ∈ interior (extChartAt I p).target := by
    rw [(isOpen_extChartAt_target p).interior_eq]
    exact (extChartAt I p).map_source (by simpa only [extChartAt_source] using hx)
  rw [inner_gradFun_eq_chartInvGram_sum g p f u hb hz]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [action_eq_partial p (X i) hf hx i (hX i), action_eq_partial p (X j) hu hx j (hX j)]

end RicciFlow.Geometry
