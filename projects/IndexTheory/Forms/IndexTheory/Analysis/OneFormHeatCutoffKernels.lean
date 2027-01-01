import IndexTheory.Analysis.OneFormHeatOperatorKernel
import IndexTheory.Analysis.HodgeLaplacianCutoffBound

/-! # The actual one-form heat cutoff Laplacian and residual kernels -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
private def oneCutoffLinear (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 1 where
  toFun α := χ • α
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    change χ x * (α x v + β x v) = χ x * α x v + χ x * β x v
    ring
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    change χ x * (c * α x v) = c * (χ x * α x v)
    ring

/-- The Hodge Laplacian of the output-cutoff heat column. -/
def oneFormHeatCutoffLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (t : ℝ) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  oneFormHeatOperatorKernel g o W ((metricHodgeLaplacianOneForm g o).comp (oneCutoffLinear χ)) t x y

/-- The cutoff operator kernel evaluates to the actual smooth differential expression. -/
theorem oneFormHeatCutoffLaplacianKernel_apply (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {t : ℝ} (ht : 0 < t) (x y : M)
    (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatCutoffLaplacianKernel g o W χ t x y b =
      let α := oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b)
      W.formVec 1 (metricHodgeLaplacianOneForm g o (χ • α)) x := by
  rw [oneFormHeatCutoffLaplacianKernel, oneFormHeatOperatorKernel_apply g o W _ ht]
  rfl

/-- The actual cutoff operator kernel is jointly continuous at all positive times. -/
theorem continuousOn_oneFormHeatCutoffLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => oneFormHeatCutoffLaplacianKernel g o W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨C, hC, hb⟩ := exists_oneFormHodgeLaplacian_cutoff_scalarSmul_jet_bound g o χ
  exact continuousOn_oneFormHeatOperatorKernel_of_jet_bound g o W _ 3 hC hb

/-- The actual cutoff commutator [Δ,χ] applied to the heat kernel. -/
def oneFormHeatCutoffResidualKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (t : ℝ) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  oneFormHeatOperatorKernel g o W (((metricHodgeLaplacianOneForm g o).comp (oneCutoffLinear χ) -
      (oneCutoffLinear χ).comp (metricHodgeLaplacianOneForm g o))) t x y

/-- The cutoff operator kernel evaluates to the actual smooth differential expression. -/
theorem oneFormHeatCutoffResidualKernel_apply (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {t : ℝ} (ht : 0 < t) (x y : M)
    (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatCutoffResidualKernel g o W χ t x y b =
      let α := oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b)
      W.formVec 1 ((metricHodgeLaplacianOneForm g o (χ • α) - χ • metricHodgeLaplacianOneForm g o α)) x := by
  rw [oneFormHeatCutoffResidualKernel, oneFormHeatOperatorKernel_apply g o W _ ht]
  rfl

/-- The actual cutoff operator kernel is jointly continuous at all positive times. -/
theorem continuousOn_oneFormHeatCutoffResidualKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => oneFormHeatCutoffResidualKernel g o W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨C, hC, hb⟩ := exists_oneFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound g o χ
  exact continuousOn_oneFormHeatOperatorKernel_of_jet_bound g o W _ 2 hC hb

/-- The Hodge Laplacian of the actual cutoff heat residual. -/
def oneFormHeatCutoffResidualLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (t : ℝ) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  oneFormHeatOperatorKernel g o W ((metricHodgeLaplacianOneForm g o).comp
      ((metricHodgeLaplacianOneForm g o).comp (oneCutoffLinear χ) -
        (oneCutoffLinear χ).comp (metricHodgeLaplacianOneForm g o))) t x y

/-- The cutoff operator kernel evaluates to the actual smooth differential expression. -/
theorem oneFormHeatCutoffResidualLaplacianKernel_apply (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {t : ℝ} (ht : 0 < t) (x y : M)
    (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatCutoffResidualLaplacianKernel g o W χ t x y b =
      let α := oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b)
      W.formVec 1 (metricHodgeLaplacianOneForm g o
        (metricHodgeLaplacianOneForm g o (χ • α) - χ • metricHodgeLaplacianOneForm g o α)) x := by
  rw [oneFormHeatCutoffResidualLaplacianKernel, oneFormHeatOperatorKernel_apply g o W _ ht]
  rfl

/-- The actual cutoff operator kernel is jointly continuous at all positive times. -/
theorem continuousOn_oneFormHeatCutoffResidualLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => oneFormHeatCutoffResidualLaplacianKernel g o W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨C, hC, hb⟩ := exists_oneFormHodgeLaplacian_cutoff_commutator_jet_bound g o χ
  exact continuousOn_oneFormHeatOperatorKernel_of_jet_bound g o W _ 4 hC hb

end IndexTheory.Analysis
