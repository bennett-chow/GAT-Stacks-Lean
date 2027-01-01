/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ExponentialMoments
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-!
# Sharp exponential-potential moments for the actual conjugate kernel

Bamler III `Prop_int_ealphaf`: any actual scalar-curvature lower bound `Rmin`
at the slice gives `integral exp(alpha*f) <= exp((n-tau*Rmin)*alpha)`.
Choosing the minimum curvature recovers the printed coefficient. This also
repairs the local sign in the source proof's definition of its `R_0`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The sharp source exponential-moment estimate, at any physical time and
scale, including the earliest slice. No entropy lower bound is required. -/
theorem integral_exp_kernelPotential_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T α Rmin : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    (∫ x, Real.exp (α * kernelPotential S.base.metric K s T p x)
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
      Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α) := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x s) :=
    (hK.smooth.contMDiff_spatial has hsT hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hf := perelmanPotential_eq_kernelPotential hK has hsT hTb p
  have hv (x : M) := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK has hsT hTb p x
  have he := integral_density_exp_potential_le (S.base.metric s) (sub_pos.mpr hsT) hu
    (hK.positive s T has hsT hTb p) (hK.mass s T has hsT hTb p) hα hR
    (fun x => by rw [hf]; exact hv x)
  rw [hf] at he
  rw [conjugateKernelMeasure_of_lt S.base.metric K hsT,
    integral_withDensity_eq_integral_toReal_smul hu.continuous.measurable.ennreal_ofReal (by simp)]
  simpa only [sliceVolume, ENNReal.toReal_ofReal (hK.positive s T has hsT hTb p _).le,
    smul_eq_mul] using he

variable [ConnectedSpace M]

/-- The same estimate for the canonically constructed kernel on a compact
regular-time slab. Kernel existence and local metric regularity are discharged. -/
theorem compactHeatKernel_integral_exp_potential_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a T : ℝ} (haT : a < T) (hJ : Icc a T ⊆ J.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let K := compactHeatKernel S.base.metric haT hg
    ∀ (s α Rmin : ℝ) (p : M), s ∈ Ico a T → α ∈ Icc (0 : ℝ) (1 / 2) →
      (∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) →
      (∫ x, Real.exp (α * kernelPotential S.base.metric K s T p x)
        ∂conjugateKernelMeasure S.base.metric K T p s) ≤
        Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α) := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric haT hg
  dsimp only
  intro s α Rmin p hs hα hR
  exact integral_exp_kernelPotential_le S hS (Ioo_subset_Icc_self.trans hJ)
    hg hK hs.1 hs.2 le_rfl p hα hR

end RicciFlow.Bamler.Structure
