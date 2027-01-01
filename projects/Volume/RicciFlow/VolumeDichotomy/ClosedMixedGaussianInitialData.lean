/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedIntegratedDirectionalPairing
import RicciFlow.VolumeDichotomy.ClosedMixedGaussianAtPole

/-! # Mixed Gaussian error in terms of the original seed and closed splitting defects -/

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

/-- On a closed Ricci flow the mixed cosine error depends only on the physical
Gram and Hessian errors of the height and the two initial derivative integrals
of the test. The test need not stay orthogonal to the height on the time slab. -/
theorem closedLine_mixed_gaussian_bound_from_initial_seed
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a B s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a B K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a B)
    (has : a ≤ s) (hsT : s < T) (hTB : T ≤ B)
    (hflow : Ioo s T ⊆ J.regular) (hcarrier : Icc s T ⊆ J.carrier)
    (p : M) (y u : ℝ → M → ℝ) (m k θ : ℝ) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let heat := fun (w : ℝ → M → ℝ) =>
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s T ×ˢ univ) ∧
        ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun q => w q x) (sliceLaplacian g t (w t) x) t
    let P (t : ℝ) (x : M) := (g t).inner x (gradientFun (g t) (y t) x)
      (gradientFun (g t) (u t) x)
    heat y → heat u → (∀ t ∈ Ioo s T, ∀ x, |u t x| ≤ m) →
      |u T p * (∫ z, Real.cos (k*z-θ) ∂ProbabilityTheory.gaussianReal (y T p)
          (2 * Real.toNNReal (T-s))) - ∫ x, u s x * Real.cos (k*y s x-θ) ∂ν s| ≤
      m*k^2 * (∫ t in s..T, ∫ x, |normGradSqFun (g t) (y t) x - 1| ∂ν t) +
        2*|k| * ((T-s) * ((∫ x, |P s x| ∂ν s) + 2 * Real.sqrt (∫ t in s..T, ∫ x,
          normSq0S (g t) x 2 (hessTensorAt (g t) (y t) x) ∂ν t) *
          Real.sqrt ((∫ x, normGradSqFun (g s) (u s) x ∂ν s) / 2))) := by
  intro g ν heat P hy hu cap
  let G t x := |normGradSqFun (g t) (y t) x - 1|
  let D t x := |(g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (y t) x)|
  have metric := hg.contMDiffOn.mono (prod_mono (Icc_subset_Icc has hTB) Subset.rfl)
  have cG : ContinuousOn (Function.uncurry G) (Icc s T ×ˢ univ) :=
    ((gradient_pairing_contMDiffOn_family g metric y y hy.1 hy.1).continuousOn.sub
      continuousOn_const).abs
  have cD : ContinuousOn (Function.uncurry D) (Icc s T ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g metric u y hu.1 hy.1).continuousOn.abs
  have mean {f : ℝ → M → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc s T ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, f t x ∂ν t) volume s T :=
    (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hsT) hTB p
      (Icc_subset_Icc has le_rfl) f hf).intervalIntegrable_of_Icc hsT.le
  have closed := closedLine_mixed_gaussian_comparison_at_terminal_pole hK hg has hsT hTB p
    u y m k θ hu.1 hy.1 hu.2 hy.2 cap
  apply closed.trans
  change (∫ t in s..T, ∫ x, m*k^2 * G t x + 2*|k| * D t x ∂ν t) ≤ _
  have expand (t : ℝ) (ht : t ∈ Ioo s T) :
      (∫ x, m*k^2 * G t x + 2*|k| * D t x ∂ν t) =
      m*k^2 * (∫ x, G t x ∂ν t) + 2*|k| * ∫ x, D t x ∂ν t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (has.trans ht.1.le) ht.2.le hTB p
    have slice {f : ℝ → M → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc s T ×ˢ univ)) :
        Integrable (f t) (ν t) := (hf.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨Ioo_subset_Icc_self ht,mem_univ x⟩)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_add ((slice cG).const_mul _) ((slice cD).const_mul _),
      integral_const_mul,integral_const_mul]
  rw [intervalIntegral.integral_congr_Ioo_of_le hsT.le expand,
    intervalIntegral.integral_add ((mean cG).const_mul _) ((mean cD).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have eqD : D = fun t x => |P t x| := by
    funext t x
    exact congrArg abs ((g t).symm x (gradientFun (g t) (u t) x) (gradientFun (g t) (y t) x))
  rw [eqD]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (closedLine_integrated_directional_pairing_le
    S hS hK hg has hsT hTB hflow hcarrier p y u hy hu) (by positivity)) _

end RicciFlow.VolumeDichotomy
