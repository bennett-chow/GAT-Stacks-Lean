import IndexTheory.Analysis.TwoFormHeatOperatorKernel
import IndexTheory.Analysis.HodgeLaplacianCutoffBound

/-! # The actual two-form heat cutoff Laplacian and residual kernels -/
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
private def twoCutoffLinear (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    DifferentialForm 𝓘(ℝ, E) M 2 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M 2 where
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
def twoFormHeatCutoffLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (t : ℝ) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :=
  twoFormHeatOperatorKernel g o W ((metricHodgeLaplacianTwoForm g o).comp (twoCutoffLinear χ)) t x y

/-- The cutoff operator kernel evaluates to the actual smooth differential expression. -/
theorem twoFormHeatCutoffLaplacianKernel_apply (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {t : ℝ} (ht : 0 < t) (x y : M)
    (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatCutoffLaplacianKernel g o W χ t x y b =
      let α := twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b)
      W.formVec 2 (metricHodgeLaplacianTwoForm g o (χ • α)) x := by
  rw [twoFormHeatCutoffLaplacianKernel, twoFormHeatOperatorKernel_apply g o W _ ht]
  rfl

/-- The actual cutoff operator kernel is jointly continuous at all positive times. -/
theorem continuousOn_twoFormHeatCutoffLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => twoFormHeatCutoffLaplacianKernel g o W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨C, hC, hb⟩ := exists_twoFormHodgeLaplacian_cutoff_scalarSmul_jet_bound g o χ
  exact continuousOn_twoFormHeatOperatorKernel_of_jet_bound g o W _ 3 hC hb

/-- The actual cutoff commutator [Δ,χ] applied to the heat kernel. -/
def twoFormHeatCutoffResidualKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (t : ℝ) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :=
  twoFormHeatOperatorKernel g o W (((metricHodgeLaplacianTwoForm g o).comp (twoCutoffLinear χ) -
      (twoCutoffLinear χ).comp (metricHodgeLaplacianTwoForm g o))) t x y

/-- The cutoff operator kernel evaluates to the actual smooth differential expression. -/
theorem twoFormHeatCutoffResidualKernel_apply (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {t : ℝ} (ht : 0 < t) (x y : M)
    (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatCutoffResidualKernel g o W χ t x y b =
      let α := twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b)
      W.formVec 2 ((metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α)) x := by
  rw [twoFormHeatCutoffResidualKernel, twoFormHeatOperatorKernel_apply g o W _ ht]
  rfl

/-- The actual cutoff operator kernel is jointly continuous at all positive times. -/
theorem continuousOn_twoFormHeatCutoffResidualKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => twoFormHeatCutoffResidualKernel g o W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨C, hC, hb⟩ := exists_twoFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound g o χ
  exact continuousOn_twoFormHeatOperatorKernel_of_jet_bound g o W _ 2 hC hb

/-- The Hodge Laplacian of the actual cutoff heat residual. -/
def twoFormHeatCutoffResidualLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (t : ℝ) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :=
  twoFormHeatOperatorKernel g o W ((metricHodgeLaplacianTwoForm g o).comp
      ((metricHodgeLaplacianTwoForm g o).comp (twoCutoffLinear χ) -
        (twoCutoffLinear χ).comp (metricHodgeLaplacianTwoForm g o))) t x y

/-- The cutoff operator kernel evaluates to the actual smooth differential expression. -/
theorem twoFormHeatCutoffResidualLaplacianKernel_apply (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {t : ℝ} (ht : 0 < t) (x y : M)
    (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatCutoffResidualLaplacianKernel g o W χ t x y b =
      let α := twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b)
      W.formVec 2 (metricHodgeLaplacianTwoForm g o
        (metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α)) x := by
  rw [twoFormHeatCutoffResidualLaplacianKernel, twoFormHeatOperatorKernel_apply g o W _ ht]
  rfl

/-- The actual cutoff operator kernel is jointly continuous at all positive times. -/
theorem continuousOn_twoFormHeatCutoffResidualLaplacianKernel (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => twoFormHeatCutoffResidualLaplacianKernel g o W χ q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨C, hC, hb⟩ := exists_twoFormHodgeLaplacian_cutoff_commutator_jet_bound g o χ
  exact continuousOn_twoFormHeatOperatorKernel_of_jet_bound g o W _ 4 hC hb

end IndexTheory.Analysis
