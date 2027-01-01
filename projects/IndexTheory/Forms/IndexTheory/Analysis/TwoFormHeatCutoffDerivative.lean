import IndexTheory.Analysis.TwoFormHeatCutoffKernels
import IndexTheory.Analysis.ContinuousLinearMapDerivative

/-! # The strong equation for the actual two-form cutoff heat kernel -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)

private local instance twoCutoffInputFiniteDimensional :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

/-- The actual output-cutoff heat kernel solves its strong heat equation in
operator norm, with its canonical cutoff residual and Hodge Laplacian. -/
theorem hasDerivAt_twoFormHeatCutoffKernel
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => if hs : 0 < s then
        χ x • W.transfer 2 (twoFormHeatKernel g o s hs) x y else 0)
      (twoFormHeatCutoffResidualKernel g o W χ t x y -
        twoFormHeatCutoffLaplacianKernel g o W χ t x y) t := by
  apply ContinuousLinearMap.hasDerivAt_of_apply
  intro b
  have hd := ((W.ι 2 x).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_twoFormHeatKernel g o t ht x y (W.ρ 2 y b))).const_smul (χ x)
  convert hd using 1
  · funext s
    change (if hs : 0 < s then χ x • W.transfer 2 (twoFormHeatKernel g o s hs) x y else 0) b =
      χ x • W.ι 2 x (if hs : 0 < s then twoFormHeatKernel g o s hs x y (W.ρ 2 y b) else 0)
    by_cases hs : 0 < s
    · simp only [hs, ↓reduceDIte, smul_apply, Whitney.Data.transfer, ContinuousLinearMap.comp_apply]
      rfl
    · simp only [hs, ↓reduceDIte, zero_apply, map_zero, smul_zero]
  · rw [sub_apply,
      twoFormHeatCutoffResidualKernel_apply g o W χ ht,
      twoFormHeatCutoffLaplacianKernel_apply g o W χ ht]
    dsimp only
    simp only [Whitney.Data.formVec, DifferentialForm.sub_apply]
    apply ContinuousAlternatingMap.ext
    intro v
    let α := twoFormHeatKernelColumn g o t ht y (W.ρ 2 y b)
    let A := metricHodgeLaplacianTwoForm g o (χ • α)
    let B := metricHodgeLaplacianTwoForm g o α
    change (A x (fun i => W.P x (v i)) + (-1 : ℝ) * (χ x * B x (fun i => W.P x (v i)))) -
        A x (fun i => W.P x (v i)) = χ x * -(B x (fun i => W.P x (v i)))
    ring

end IndexTheory.Analysis
