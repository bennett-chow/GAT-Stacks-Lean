/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedHeat

/-!
# Exact weighted evolution of the actual Perelman bracket

The exact adjoint source retains the squared soliton defect. Pairing with an
arbitrary smooth signed spacetime weight gives the identity used in Bamler III
`eq_int_M_ealph_computation`, before estimating its exponential weight.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact physical-time adjoint source of the actual Perelman density.
Only the Ricci equation before the pole is required. -/
theorem kernel_perelman_heatAdjoint_eq
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p x : M) :
    heatAdjoint S.base.metric (fun r => terminalV S K p T (T - r)) t x =
      -(2 * (T - t) * kernelSolitonDefectSq S.base.metric K t T p x * K p T x t) := by
  have hK' := hK.restrict hg le_rfl (ht.1.trans ht.2) hTb
  have hτ : T - t ∈ Ioo 0 (T - a) :=
    ⟨sub_pos.mpr ht.2, sub_lt_sub_left ht.1 T⟩
  have hd := terminalV_hasDerivAt S hS hflow hK' le_rfl hτ p x
  dsimp only at hd
  rw [heatAdjoint_reverse_eq S hS T _ (hflow ht) x, hd.deriv]
  simp only [sub_sub_cancel] at *
  have hu : terminalDensity K p T (T - t) = (fun y => K p T y t) := by
    funext y
    simp only [terminalDensity, sub_sub_cancel]
  have hf : terminalPotential (Module.finrank ℝ E) K p T (T - t) =
      kernelPotential S.base.metric K t T p := by
    unfold terminalPotential
    rw [hu, perelmanPotential_eq_kernelPotential hK ht.1.le ht.2 hTb p]
  simp only [hessianSec_eq_hessTensorAt, hf, hu, sliceLaplacian,
    SolutionOn.scalar, SolutionFamily.scalar]
  unfold kernelSolitonDefectSq
  ring

/-- Exact differentiation of the actual scalar bracket against any smooth
signed spacetime test, with no Harnack or entropy bound assumed. -/
theorem kernel_perelman_test_integral_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M)
    {ψ : ℝ → M → ℝ}
    (hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo a T ×ˢ univ)) :
    HasDerivAt (fun r => ∫ x, ψ r x *
      perelmanDifferentialBracket (S.base.metric r) (T - r)
        (kernelPotential S.base.metric K r T p) x
        ∂conjugateKernelMeasure S.base.metric K T p r)
      (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
        perelmanDifferentialBracket (S.base.metric t) (T - t)
          (kernelPotential S.base.metric K t T p) x +
        2 * (T - t) * ψ t x * kernelSolitonDefectSq S.base.metric K t T p x
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hgs := hg.contMDiffOn_interior.mono
    (show Ioo a T ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans_le hTb⟩, hq.2⟩)
  have hv := (terminalV_forward_contMDiffOn S hg hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hd := heat_adjoint_pairing_hasDerivAt isOpen_Ioo ht S.base.metric
    (chartGramMatrix_joint_contMDiffOn S.base.metric (Ioo a T) hgs)
    (u := ψ) hψ (v := fun r => terminalV S K p T (T - r)) hv
  change HasDerivAt (fun r => ∫ x, ψ r x * terminalV S K p T (T - r) x
    ∂sliceVolume S.base.metric r)
    (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
      terminalV S K p T (T - t) x -
      ψ t x * heatAdjoint S.base.metric (fun r => terminalV S K p T (T - r)) t x
      ∂sliceVolume S.base.metric t) t at hd
  have hchange (r : ℝ) (hr : r ∈ Ioo a T) (χ : M → ℝ) :
      (∫ x, χ x * perelmanDifferentialBracket (S.base.metric r) (T - r)
          (kernelPotential S.base.metric K r T p) x
          ∂conjugateKernelMeasure S.base.metric K T p r) =
      ∫ x, χ x * terminalV S K p T (T - r) x ∂sliceVolume S.base.metric r := by
    rw [conjugateKernelMeasure_of_lt S.base.metric K hr.2]
    have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y r) :=
      (hK.smooth.contMDiff_spatial hr.1.le hr.2 hTb).comp
      (contMDiff_const.prodMk contMDiff_id (I := I) (M := M))
    simp_rw [integral_withDensity_eq_integral_toReal_smul
      hu.continuous.measurable.ennreal_ofReal (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    rw [terminalV_eq_kernel_bracket_mul_density S hK hr.1.le hr.2 hTb p x]
    simp only [ENNReal.toReal_ofReal (hK.positive r T hr.1.le hr.2 hTb p x).le,
      smul_eq_mul]
    ring
  have he := hd.congr_deriv (show _ = (∫ x,
      (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
        perelmanDifferentialBracket (S.base.metric t) (T - t)
          (kernelPotential S.base.metric K t T p) x +
      2 * (T - t) * ψ t x * kernelSolitonDefectSq S.base.metric K t T p x
        ∂conjugateKernelMeasure S.base.metric K T p t) from by
    rw [conjugateKernelMeasure_of_lt S.base.metric K ht.2]
    have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y t) :=
      (hK.smooth.contMDiff_spatial ht.1.le ht.2 hTb).comp
      (contMDiff_const.prodMk contMDiff_id (I := I) (M := M))
    simp_rw [integral_withDensity_eq_integral_toReal_smul
      hu.continuous.measurable.ennreal_ofReal (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    rw [terminalV_eq_kernel_bracket_mul_density S hK ht.1.le ht.2 hTb p x,
      kernel_perelman_heatAdjoint_eq S hS hflow hg hK ht hTb p x]
    simp only [ENNReal.toReal_ofReal (hK.positive t T ht.1.le ht.2 hTb p x).le,
      smul_eq_mul]
    ring)
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hchange r hr (ψ r)

end RicciFlow.Bamler.Entropy
