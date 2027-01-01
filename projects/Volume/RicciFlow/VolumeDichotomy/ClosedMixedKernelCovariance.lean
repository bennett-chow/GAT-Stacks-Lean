/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMixedGaussianInitialData
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance

/-! # A covariance bound for every smooth initial test of the actual transition kernel -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Quantitatively factor the mixed cosine test against one actual transition
measure. Only the bounded smooth seed on the earlier closed slice is supplied.
Its bounded caloric evolution and terminal value come from that same kernel. -/
theorem closedLine_mixed_kernel_covariance_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hflow : Ioo s T ⊆ J.regular) (hcarrier : Icc s T ⊆ J.carrier)
    (p : M) (y : ℝ → M → ℝ) (φ : M → ℝ) (B k θ : ℝ) :
    let g := S.base.metric
    let ν r := conjugateKernelMeasure g K T p r
    let D x := (g s).inner x (gradientFun (g s) (y s) x) (gradientFun (g s) φ x)
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry y) (Icc s T ×ˢ univ) →
    (∀ r ∈ Ioo s T, ∀ x, HasDerivAt (fun t => y t x) (sliceLaplacian g r (y r) x) r) →
    ContMDiff I 𝓘(ℝ) ∞ φ → (∀ x, |φ x| ≤ B) →
      |(∫ x, φ x ∂ν s) * (∫ z, Real.cos (k*z-θ) ∂ProbabilityTheory.gaussianReal (y T p)
        (2 * Real.toNNReal (T-s))) - ∫ x, φ x * Real.cos (k*y s x-θ) ∂ν s| ≤
        B*k^2 * (∫ r in s..T, ∫ x, |normGradSqFun (g r) (y r) x - 1| ∂ν r) +
          2*|k| * ((T-s) * ((∫ x, |D x| ∂ν s) + 2 * Real.sqrt (∫ r in s..T, ∫ x,
            normSq0S (g r) x 2 (hessTensorAt (g r) (y r) x) ∂ν r) *
              Real.sqrt ((∫ x, normGradSqFun (g s) φ x ∂ν s) / 2))) := by
  intro g ν D sy heat sφ cap
  let u := kernelEvolution g K s φ
  have hs : s ∈ Ico a b := ⟨has,hsT.trans_le hTb⟩
  have init : u s = φ := funext (kernelEvolution_self g K s φ)
  have terminal : u T p = ∫ x, φ x ∂ν s := hK.kernelEvolution_eq_integral has hsT.le hTb p φ
  have est := closedLine_mixed_gaussian_bound_from_initial_seed S hS hK hg has hsT hTb
    hflow hcarrier p y u B k θ ⟨sy,heat⟩
    ⟨(hK.smoothInitial s hs φ sφ).mono (prod_mono (Icc_subset_Icc le_rfl hTb) Subset.rfl),
      fun r hr x => (hK.solvesContinuousData s hs φ sφ.continuous).equation r
        ⟨hr.1,hr.2.trans_le hTb⟩ x⟩
    (fun r hr x => kernelEvolution_abs_le hK has hr.1.le (hr.2.le.trans hTb) sφ.continuous cap x)
  simpa only [init,terminal] using est

end RicciFlow.VolumeDichotomy
