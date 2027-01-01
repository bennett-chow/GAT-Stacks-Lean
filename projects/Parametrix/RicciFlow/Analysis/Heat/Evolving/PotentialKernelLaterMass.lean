/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity
import RicciFlow.Analysis.Parabolic.FiniteAdjointPairing
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-!
# Actual later-volume mass variation for a potential kernel

The derivative is the integral of the density times the volume rate minus the
potential. A constructed collar supplies the same identity at the final face.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine later-volume mass derivative at every interior positive gap. -/
theorem IsClassicalPotentialKernelCore.later_mass_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b s t : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (has : a ≤ s) (hst : s < t) (htb : t < b) (y : M) :
    HasDerivAt (fun r => ∫ x, K x r y s ∂sliceVolume g r)
      (∫ x, (volumeRateWithin g a b t x - Q t x) * K x t y s ∂sliceVolume g t) t := by
  let u := fun r x => K x r y s
  let du := fun r => laplacianSubPotential (g r) (Q r) (u r)
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo s b ×ˢ univ) :=
    ((hK.kernelSmoothOn hg hQ).contMDiffOn_fixed_earlier_pole has y).mono
      (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hsub : Ioo s b ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ :=
    fun p hp => ⟨⟨has.trans_lt hp.1.1, hp.1.2⟩, hp.2⟩
  have hgs := hg.contMDiffOn_interior.mono hsub
  have hLap := contMDiffOn_laplacian_of_joint_metric_within_normed g hgs hu
  have hq := (PotentialLocallySmoothOn.continuousOn hQ).mono
    (show Ioo s b ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ from
      fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le⟩, hp.2⟩)
  have hdu : ContinuousOn (Function.uncurry du) (Ioo s b ×ˢ univ) := by
    exact hLap.continuousOn.sub (hq.mul hu.continuousOn)
  have hd (r : ℝ) (hr : r ∈ Ioo s b) (x : M) : HasDerivAt (fun q => u q x) (du r x) r :=
    (hK.forward s r has hr.1 hr.2.le x y).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hp := heat_adjoint_pairing_hasDerivAt_finite g isOpen_Ioo hgs
    u (fun _ _ => 1) du (fun _ _ => 0) hu.continuousOn continuousOn_const
    hdu continuousOn_const hd (fun r _ _ => hasDerivAt_const r (1 : ℝ))
    ⟨hst, htb⟩ (hK.spatialSmooth s t has hst htb.le y) contMDiff_const
  simp only [mul_one] at hp
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [laplacian_const (LeviCivita (g t)) (g t) 1 x,
    volumeRateWithin_eq_half_traceTimeDerivMetric g ⟨has.trans_lt hst, htb⟩ x]
  dsimp only [du, u, laplacianSubPotential]
  ring

/-- The same exact moving-volume derivative holds through the closed final
face. The collar coefficients and kernel are outputs of the construction. -/
theorem IsClassicalPotentialKernelCore.later_mass_hasDerivWithinAt
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b s t : ℝ}
    {K : KernelFunction M} (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    HasDerivWithinAt (fun r => ∫ x, K x r y s ∂sliceVolume g r)
      (∫ x, (volumeRateWithin g a b t x - Q t x) * K x t y s ∂sliceVolume g t)
      (Icc s b) t := by
  have hab : a < b := has.trans_lt (hst.trans_le htb)
  have ht : t ∈ Icc a b := ⟨has.trans hst.le, htb⟩
  obtain ⟨ε, hε, G, Qext, L, heG, heQ, hQext, hG, hL, heK⟩ :=
    hK.exists_collar hab.le hg hQ
  have hd := (hL.later_mass_hasDerivAt hG hQext (by linarith) hst
    (by linarith) y).hasDerivWithinAt (s := Icc s b)
  have he (r : ℝ) (hr : r ∈ Icc s b) (hsr : s < r) :
      (∫ x, K x r y s ∂sliceVolume g r) = ∫ x, L x r y s ∂sliceVolume G r := by
    have hgr := heG ⟨has.trans hr.1, hr.2⟩
    simp only [sliceVolume, hgr]
    apply integral_congr_ae
    filter_upwards with x
    exact (heK (show ((r, x), (s, y)) ∈ kernelDomain M a b from
      ⟨has, hsr, hr.2⟩)).symm
  have hd' := hd.congr_of_eventuallyEq
    (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)]
        with r hr hsr
      exact he r hr hsr)
    (he t ⟨hst.le, htb⟩ hst)
  apply hd'.congr_deriv
  have hgr := heG ht
  simp only [sliceVolume, hgr]
  apply integral_congr_ae
  filter_upwards with x
  have hv := volumeRateWithin_restrict hG (show a - ε ≤ a by linarith) hab
    (show b ≤ b + ε by linarith) ht x
  rw [← hv, volumeRateWithin_congr_metric heG ht x, heQ ht]
  congr 1
  exact heK (show ((t, x), (s, y)) ∈ kernelDomain M a b from ⟨has, hst, htb⟩)

end RicciFlow.Analysis.Heat.Evolving
