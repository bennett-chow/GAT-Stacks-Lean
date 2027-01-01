/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualSourcePairing
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualHeatSeedPairing
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualAgeAlgebra

/-! # Actual heat comparison for the scalar commutator on an ordinary row

The actual original commutator minus the heat evolution of its literal
initial data is tested by the same-pole dual. Its right side retains the
normalized tensor and scalar defects. No soliton identity or source L1
norm is assumed.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving _root_.RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact finite-row weak heat comparison for the actual weighted
Laplacian commutator. Both terms use the original kernel and its original
distinguished measure. All displayed source integrability is derived. -/
theorem closedTangent_actual_scalar_commutator_heat_comparison
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b c d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc c d ⊆ J.carrier) (p : M) (W : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc c d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo c d, ∀ x,
      HasDerivAt (fun t => u t x) (sliceLaplacian S.base.metric r (u r) x) r) :
    let g := S.base.metric
    let f (r : ℝ) := kernelPotential g K r T p
    let E₀ (r : ℝ) (x : M) := W-perelmanDifferentialBracket (g r) (T-r) (f r) x
    let B (r : ℝ) (x : M) := (T-r)*(sliceLaplacian g r (u r) x-
      (g r).inner x (gradientFun (g r) (f r) x) (gradientFun (g r) (u r) x))
    let A (r : ℝ) (x : M) := metricRicciAt (g r) x+hessTensorAt (g r) (f r) x-
      (1/(2*(T-r))) • metricTensor0S (g r) x
    let F (r : ℝ) (x : M) := 2*(T-r)*inner0S (g r) x 2 (A r x)
        (hessTensorAt (g r) (u r) x)-
      (g r).inner x (gradientFun (g r) (E₀ r) x) (gradientFun (g r) (u r) x)
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let R (r : ℝ) := ∫ x, F r x*v r x ∂ν r
    (∀ r ∈ Icc c d, Integrable (fun x => F r x*v r x) (ν r)) ∧
      IntervalIntegrable R volume c d ∧
      (∫ x, B d x*ψ x ∂ν d)-
        (∫ x, kernelEvolution g K c (B c) d x*ψ x ∂ν d) = ∫ r in c..d, R r := by
  intro g f E₀ B A F ν v R
  let H₀ (r : ℝ) (x : M) := ((Module.finrank ℝ E : ℝ)/2+W)*r+(T-r)*f r x
  let B₀ (r : ℝ) (x : M) := (T-r)*sliceLaplacian g r (u r) x-
    (g r).inner x (gradientFun (g r) (H₀ r) x) (gradientFun (g r) (u r) x)
  let F₀ (r : ℝ) (x : M) := 2*inner0S (g r) x 2
      ((T-r) • metricRicciAt (g r) x+hessTensorAt (g r) (H₀ r) x-
        (1/2 : ℝ) • metricTensor0S (g r) x) (hessTensorAt (g r) (u r) x)-
    (g r).inner x (gradientFun (g r) (E₀ r) x) (gradientFun (g r) (u r) x)
  let R₀ (r : ℝ) := ∫ x, F₀ r x*v r x ∂ν r
  have htime : Icc c d ⊆ Ico a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans_lt hdT⟩
  have hfs (r : ℝ) (hr : r ∈ Icc c d) : ContMDiff I 𝓘(ℝ) ∞ (f r) :=
    kernelPotential_contMDiff hK (htime hr).1 (htime hr).2 hTb p
  have hB (r : ℝ) (hr : r ∈ Icc c d) : B₀ r = B r := by
    funext x
    exact closedTangent_age_potential_commutator_eq (g r) (hfs r hr) (u r) (T-r)
      (((Module.finrank ℝ E : ℝ)/2+W)*r) x
  have hF (r : ℝ) (hr : r ∈ Icc c d) : F₀ r = F r := by
    funext x
    have htensor := closedTangent_age_potential_tensor_eq (g r) (hfs r hr)
      (sub_pos.mpr (htime hr).2).ne' (((Module.finrank ℝ E : ℝ)/2+W)*r) x
    change 2*inner0S (g r) x 2 _ _-_ = _
    rw [htensor,inner0S_smul_left]
    ring
  have hR (r : ℝ) (hr : r ∈ Icc c d) : R₀ r = R r := by
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun y : ℝ => y*v r x) (congrFun (hF r hr) x)
  have hFTC := closedTangent_actual_scalar_commutator_dual_integral S hS hflow hg hK
    hac hcd hdT hTb hcarrier p W hψ u hu hheat
  change (∀ r ∈ Icc c d, Integrable (fun x => F₀ r x*v r x) (ν r)) ∧
    IntervalIntegrable R₀ volume c d ∧
    (∫ x, B₀ d x*ψ x ∂ν d)-(∫ x, B₀ c x*v c x ∂ν c) = ∫ r in c..d, R₀ r at hFTC
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc c d ⊆ Icc a b from fun r hr =>
      ⟨(htime hr).1,(htime hr).2.le.trans hTb⟩) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono htime Subset.rfl)
  have hL := RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed g hm hu
  have hP := gradient_pairing_contMDiffOn_family g hm f u hf hu
  have hBsmooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry B) (Icc c d ×ˢ univ) :=
    (contMDiffOn_const.sub contMDiffOn_fst).mul (hL.sub hP)
  have hBc : ContMDiff I 𝓘(ℝ) ∞ (B c) := hBsmooth.comp_contMDiff
    (f := fun x : M => (c,x)) (contMDiff_const.prodMk contMDiff_id)
    (fun _ => ⟨left_mem_Icc.mpr hcd.le,mem_univ _⟩)
  have hseed := closedTangent_doob_dual_heat_seed_pairing hK hg hac hcd hdT hTb p hψ hBc
  have hri : IntervalIntegrable R volume c d := hFTC.2.1.congr_uIoo (by
    intro r hr
    have hr' : r ∈ Ioo c d := by simpa only [uIoo_of_lt hcd] using hr
    exact hR r ⟨hr'.1.le,hr'.2.le⟩)
  have htimeeq : (∫ r in c..d, R₀ r) = ∫ r in c..d, R r :=
    intervalIntegral.integral_congr (fun r hr => hR r (by simpa only [uIcc_of_le hcd.le] using hr))
  refine ⟨?_,hri,?_⟩
  · intro r hr
    rw [← hF r hr]
    exact hFTC.1 r hr
  · have heq := hFTC.2.2
    rw [hB d (right_mem_Icc.mpr hcd.le),hB c (left_mem_Icc.mpr hcd.le),htimeeq] at heq
    rw [hseed]
    exact heq

end RicciFlow.VolumeDichotomy
