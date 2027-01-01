import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative
import IndexTheory.Geometry.MetricChartCoefficients
import DifferentialGeometry.Geometry.Curvature.Riemann.Defs
import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.EntryDerivatives

/-! # Curvature from the actual Euclidean metric coefficient two-jet

The private coordinate calculation is adapted from the pinned upstream
`Geometry/Curvature/Coordinates/MetricJet/ChartBridge.lean`, retaining its
Christoffel and inverse-Gram identities without importing its unrelated
PDE and time-evolution consumers.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold Topology ContDiff Matrix
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def metricJetAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) :=
  (f x, fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x)

private def chartGramPi (g : SmoothRiemannianMetric I M) (α : M) :
    E → (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :=
  fun w l m => chartGramOnE (I := I) g α l m w

private theorem chartGramPi_apply (g : SmoothRiemannianMetric I M) (α : M) (w : E)
    (l m : Fin (Module.finrank ℝ E)) :
    chartGramPi (I := I) g α w l m = chartGramOnE (I := I) g α l m w := rfl

private theorem metricJetAt_chartGram_d1 (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (i l m : Fin (Module.finrank ℝ E)) :
    (metricJetAt (chartGramPi (I := I) g α) y).2.1 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) l m
      = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l m) y := by
  simp only [metricJetAt]
  rw [fderiv_matEntry hG (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) l m]
  rfl

private theorem metricJetAt_chartGram_d2 (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (m i l j : Fin (Module.finrank ℝ E)) :
    (metricJetAt (chartGramPi (I := I) g α) y).2.2 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) l j
      = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j)) y := by
  simp only [metricJetAt]
  rw [fderiv2_matEntry hG2 (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E m) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) l j]
  have hinner : (fun w => (fderiv ℝ (chartGramPi (I := I) g α) w) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) l j)
      =ᶠ[nhds y] DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g α l j) := by
    filter_upwards [hG1] with w hw
    rw [fderiv_matEntry hw (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i) l j]
    rfl
  rw [hinner.fderiv_eq]
  rfl

private theorem metricJetAt_chartGram_invGram (g : SmoothRiemannianMetric I M) (α : M) (y : E)
    (k l : Fin (Module.finrank ℝ E)) :
    (Matrix.of (metricJetAt (chartGramPi (I := I) g α) y).1)⁻¹ k l = chartInvGramOnE (I := I) g α k l
      y := by
  have hmat : Matrix.of (metricJetAt (chartGramPi (I := I) g α) y).1
      = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm y) := by
    ext a b
    simp only [metricJetAt, chartGramPi, chartGramOnE_def, Matrix.of_apply]
  rw [hmat, chartInvGramOnE_def]
  simp only [chartInvGramMatrix]

private theorem chartChristoffel_eq_jet (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y) (i j k : Fin (Module.finrank ℝ E)) :
    chartChristoffel (I := I) g α i j k y
      = jetChristoffel (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (metricJetAt (chartGramPi (I := I) g α) y) i j k := by
  rw [chartChristoffel_def]
  simp only [jetChristoffel]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [metricJetAt_chartGram_invGram g α y k l, chartInvGramOnE_def,
    metricJetAt_chartGram_d1 g α hG i l j, metricJetAt_chartGram_d1 g α hG j l i, metricJetAt_chartGram_d1 g α hG l i j]

private theorem chartChristoffelDeriv_eq_jet (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (m i j k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α i j k) y
      = jetChristoffelDeriv (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (metricJetAt (chartGramPi (I := I) g α) y) m i j k := by
  rw [partialDeriv_chartChristoffel_eq g α m i j k hy]
  simp only [jetChristoffelDeriv]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_chartInvGramOnE_eq g α y m k l hy]
  simp only [chartChristoffelBracket, chartChristoffelBracketDeriv, metricJetAt_chartGram_invGram g α y,
    metricJetAt_chartGram_d1 g α hG, metricJetAt_chartGram_d2 g α hG1 hG2]

private theorem chartRiemann_eq_jet (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hG : DifferentiableAt ℝ (chartGramPi (I := I) g α) y)
    (hG1 : ∀ᶠ w in nhds y, DifferentiableAt ℝ (chartGramPi (I := I) g α) w)
    (hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi (I := I) g α) w) y)
    (i j k l : Fin (Module.finrank ℝ E)) :
    chartRiemannTensor (I := I) g α i j k l y
      = jetRiemann (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (metricJetAt (chartGramPi (I := I) g α) y) i j k l := by
  rw [chartRiemannTensor_def]
  simp only [jetRiemann]
  rw [chartChristoffelDeriv_eq_jet g α hy hG hG1 hG2 j i k l,
    chartChristoffelDeriv_eq_jet g α hy hG hG1 hG2 k i j l]
  congr 1
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [chartChristoffel_eq_jet g α hG j m l, chartChristoffel_eq_jet g α hG i k m,
    chartChristoffel_eq_jet g α hG k m l, chartChristoffel_eq_jet g α hG i j m]


/-- The actual coordinate curvature uses only the actual metric coefficient
matrix and its first two derivatives. Smoothness and derivative compatibility
are derived from the metric on its open domain. -/
theorem chartRiemannTensor_eq_metricCoefficients_twoJet
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (α x : U) (i j k l : Fin (Module.finrank ℝ E)) :
    let G : E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
      fun y a b => metricCoefficientsOnOpen U g y
        (Tensor.Coordinates.chartModelBasis E a) (Tensor.Coordinates.chartModelBasis E b)
    chartRiemannTensor g α i j k l x =
      jetRiemann (Tensor.Coordinates.chartModelBasis E)
        (G x, fderiv ℝ G x, fderiv ℝ (fderiv ℝ G) x) i j k l := by
  intro G
  let F := chartGramPi g α
  have htarget : (extChartAt 𝓘(ℝ,E) α).target = (U : Set E) := extChartAt_opens_target U α
  have hF : ContDiffOn ℝ ∞ F U := by
    apply contDiffOn_pi.mpr
    intro a
    apply contDiffOn_pi.mpr
    intro b
    simpa only [F,chartGramPi,htarget] using chartGramOnE_contDiffOn g α a b
  have hx : (U : Set E) ∈ 𝓝 (x : E) := U.isOpen.mem_nhds x.property
  have hFx : ContDiffAt ℝ ∞ F (x : E) := hF.contDiffAt hx
  have hF1 : ∀ᶠ y in 𝓝 (x : E), DifferentiableAt ℝ F y := by
    filter_upwards [hx] with y hy
    exact (hF.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) (x : E) :=
    (hFx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have heq : F =ᶠ[𝓝 (x : E)] G := by
    filter_upwards [hx] with y hy
    funext a b
    exact chartGramOnE_eq_metricCoefficientsOnOpen U g α ⟨y,hy⟩ a b
  have hjet : metricJetAt F (x : E) = metricJetAt G (x : E) := by
    simp only [metricJetAt]
    rw [heq.eq_of_nhds,heq.fderiv_eq,heq.fderiv.fderiv_eq]
  have hy : (x : E) ∈ interior (extChartAt 𝓘(ℝ,E) α).target := by
    rw [htarget,U.isOpen.interior_eq]
    exact x.property
  exact (chartRiemann_eq_jet g α hy (hFx.differentiableAt (by simp)) hF1 hF2 i j k l).trans
    (congrArg (fun J => jetRiemann (Tensor.Coordinates.chartModelBasis E) J i j k l) hjet)

/-- The actual coordinate connection uses only the actual metric coefficient
matrix and its first derivative. Smoothness and derivative compatibility
are derived from the metric on its open domain. -/
theorem chartChristoffel_eq_metricCoefficients_twoJet
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (α x : U) (i j k : Fin (Module.finrank ℝ E)) :
    let G : E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
      fun y a b => metricCoefficientsOnOpen U g y
        (Tensor.Coordinates.chartModelBasis E a) (Tensor.Coordinates.chartModelBasis E b)
    chartChristoffel g α i j k x =
      jetChristoffel (Tensor.Coordinates.chartModelBasis E)
        (G x, fderiv ℝ G x, fderiv ℝ (fderiv ℝ G) x) i j k := by
  intro G
  let F := chartGramPi g α
  have htarget : (extChartAt 𝓘(ℝ,E) α).target = (U : Set E) := extChartAt_opens_target U α
  have hF : ContDiffOn ℝ ∞ F U := by
    apply contDiffOn_pi.mpr
    intro a
    apply contDiffOn_pi.mpr
    intro b
    simpa only [F,chartGramPi,htarget] using chartGramOnE_contDiffOn g α a b
  have hx : (U : Set E) ∈ 𝓝 (x : E) := U.isOpen.mem_nhds x.property
  have hFx : ContDiffAt ℝ ∞ F (x : E) := hF.contDiffAt hx
  have heq : F =ᶠ[𝓝 (x : E)] G := by
    filter_upwards [hx] with y hy
    funext a b
    exact chartGramOnE_eq_metricCoefficientsOnOpen U g α ⟨y,hy⟩ a b
  have hjet : metricJetAt F (x : E) = metricJetAt G (x : E) := by
    simp only [metricJetAt]
    rw [heq.eq_of_nhds,heq.fderiv_eq,heq.fderiv.fderiv_eq]
  exact (chartChristoffel_eq_jet g α (hFx.differentiableAt (by simp)) i j k).trans
    (congrArg (fun J => jetChristoffel (Tensor.Coordinates.chartModelBasis E) J i j k) hjet)

end IndexTheory
