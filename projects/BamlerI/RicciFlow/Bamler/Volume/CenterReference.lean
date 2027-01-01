/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.Center
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarPreservation

/-!
# Center volume with the original entropy reference

An actual intermediate center ball has a lower volume bound expressed in
the original-reference entropy. Scalar comparison propagates the original
lower bound to the intermediate slice. Nash scale antitonicity then replaces
the recent entropy by the original entropy in the correct direction.

This is the volume step `eq_B_vol_HK_L_infty` in Bamler I,
arXiv:2008.07093v3, proof of `Thm_HK_Linfty_bound`. The same actual kernel,
intermediate metric, ball, and Riemannian volume are retained.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual center-volume lower bound retains the original entropy
reference `s` and its scalar lower bound. The ball and its volume use `g(r)`,
while its radius and Gaussian normalization use the recent gap `t-r`. -/
theorem IsHnCenter.volume_lower_bound_original_reference
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) {x z : M}
    (hz : IsHnCenter S.family.metric K x t r z) (hA : 1 < A)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    (1 - A⁻¹) * (4 * Real.pi * Real.exp 1 * (t - r)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K s t x -
        Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - r) * Rmin) / (A - 1))) ≤
      (riemannianVolumeMeasure I M (S.family.metric r)).real
        (riemannianBallOf (S.family.metric r) z
          (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r))))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hflowt : Ioo a t ⊆ D.regular :=
    fun q hq => hflow ⟨hq.1, hq.2.trans_le htb⟩
  have hcart : Icc a t ⊆ D.carrier :=
    fun q hq => hcarrier ⟨hq.1, hq.2.trans htb⟩
  have hRr : ∀ y, Rmin ≤ metricScalarAt (S.family.metric r) y :=
    scalar_lower_bound_preserved S hS
      (fun q (hq : q ∈ Icc s t) => hcarrier ⟨has.trans hq.1, hq.2.trans htb⟩)
      (fun q (hq : q ∈ Ioo s t) => hflow ⟨has.trans_lt hq.1, hq.2.trans_le htb⟩)
      hR r ⟨hsr.le, hrt.le⟩
  have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg htb hflowt hcart hn x
  have hrecent : t - r ∈ Ioc 0 (t - a) :=
    ⟨sub_pos.mpr hrt, sub_le_sub_left (has.trans hsr.le) t⟩
  have horiginal : t - s ∈ Ioc 0 (t - a) :=
    ⟨sub_pos.mpr (hsr.trans hrt), sub_le_sub_left has t⟩
  have hN : pointedNashEntropy S.family.metric K s t x ≤
      pointedNashEntropy S.family.metric K r t x := by
    simpa only [sub_sub_cancel] using
      hmono hrecent horiginal (sub_le_sub_left hsr.le t)
  have hvolume := IsHnCenter.volume_lower_bound S hS hK hg (has.trans hsr.le) hrt htb
    hflowt hcart hn hz hA Rmin hRr
  have hcoefficient : 0 ≤
      (1 - A⁻¹) * (4 * Real.pi * Real.exp 1 * (t - r)) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    mul_nonneg (sub_nonneg.mpr ((inv_le_one₀ (lt_trans zero_lt_one hA)).mpr hA.le))
      (Real.rpow_nonneg (by positivity) _)
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub_right hN _)) hcoefficient).trans hvolume

end RicciFlow.Analysis.Heat.Evolving
