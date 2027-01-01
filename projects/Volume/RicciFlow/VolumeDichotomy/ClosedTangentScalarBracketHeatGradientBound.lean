/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketWeightedBochner
import RicciFlow.Analysis.Heat.Evolving.GradientComparison

/-! # Propagating the actual initial C1 bound on a closed Ricci-flow row

Compare Chow et al., The Ricci Flow: Techniques and Applications, Part IV,
MSM293, Chapter 6 (`tex/Chapter-06.tex`), `eq: grad est unif heat RF` and
`prop:grad est for heat eqn 1`. The proof uses the same actual closed kernel
for endpoint comparison and assumes no curvature sign.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine heat test retains its initial gradient-square bound through
both endpoints. The same actual closed kernel supplies comparison; no
independent maximum principle or intermediate gradient bound is an input. -/
theorem closedTangent_heat_test_gradient_sq_le_initial
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d C : ℝ} (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hdb : d ≤ b) (hflow : Ioo c d ⊆ J.regular)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ y,
      HasDerivAt (fun q => u q y) (sliceLaplacian S.base.metric r (u r) y) r)
    (hgrad : ∀ x, normGradSqFun (S.base.metric c) (u c) x ≤ C)
    {t : ℝ} (ht : t ∈ Icc c d) (x : M) :
    normGradSqFun (S.base.metric t) (u t) x ≤ C := by
  let g := S.base.metric
  let Q (r : ℝ) := normGradSqFun (g r) (u r)
  rcases ht.1.eq_or_lt with he | hct
  · subst t
    exact hgrad x
  have hm := hg.contMDiffOn.mono
    (prod_mono (Icc_subset_Icc hac hdb) Subset.rfl)
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q) (Icc c d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hu
  have huopen := hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hsub (r : ℝ) (hr : r ∈ Ioo c t) (y : M) :
      deriv (fun q => Q q y) r-sliceLaplacian g r (Q r) y ≤ 0 := by
    have hrd : r ∈ Ioo c d := ⟨hr.1,hr.2.trans_le ht.2⟩
    have hb := heat_gradient_pairing_evolution S hS hg hac hdb hflow u u huopen huopen hrd
      (hheat r hrd) (hheat r hrd) y
    change deriv (fun q => Q q y) r-sliceLaplacian g r (Q r) y =
      -2*normSq0S (g r) y 2 (hessTensorAt (g r) (u r) y) at hb
    rw [hb]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (normSq0S_nonneg _ _ _ _)
  have hc := subsolution_le_kernelEvolution hK hg hac hct (ht.2.trans hdb) Q
    (hQ.mono (prod_mono
      (fun r hr => ⟨hr.1.le,(hr.2.le.trans ht.2)⟩) Subset.rfl))
    (hQ.continuousOn.mono (prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl)) hsub x
  have huc : ContMDiff I 𝓘(ℝ) ∞ (u c) := hu.comp_contMDiff
    (f := fun y : M => (c,y)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨left_mem_Icc.mpr (ht.1.trans ht.2),mem_univ _⟩)
  let ν := conjugateKernelMeasure g K t x c
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hac hct.le (ht.2.trans hdb) x
  have hqi : Integrable (Q c) ν :=
    ((normGradSqFun_contMDiff (g c) huc).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi := integral_mono hqi (integrable_const (μ := ν) C) hgrad
  have hev : kernelEvolution g K c (Q c) t x = ∫ y, Q c y ∂ν :=
    hK.kernelEvolution_eq_integral hac hct.le (ht.2.trans hdb) x (Q c)
  rw [hev] at hc
  exact hc.trans (by simpa using hi)

end RicciFlow.VolumeDichotomy
