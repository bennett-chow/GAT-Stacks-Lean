/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianKernelLevelMass
import RicciFlow.Bamler.Variance.GaussianTail

/-! # Actual kernel-column superlevel mass localized at an H-center -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual column level mass can be localized near the genuine H-center
with a Gaussian probability tail. Super-Ricci monotonicity is derived from the
actual Ricci-flow equation, not supplied as an extra premise. -/
theorem actual_kernel_column_localized_superlevel_mass
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w z : M)
    (hz : IsHnCenter S.family.metric K x t r z) (R : ℝ) :
    let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
      (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
    let L := B ^ 2 * Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
      4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin))
    (K x t w s) ^ 2 ≤ 4 * L *
      ((conjugateKernelMeasure S.family.metric K t x r).real
        ({y | K x t w s / 2 ≤ K y r w s} ∩ riemannianBallOf (S.family.metric r) z R) +
      Real.exp (-(max (R - Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))) 0) ^ 2 /
        (4 * (t - r)))) := by
  dsimp only
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let V := {y | K x t w s / 2 ≤ K y r w s}
  let U := riemannianBallOf (S.family.metric r) z R
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  have hSR (q : ℝ) (hq : q ∈ Ioo r t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric q) y v v ≤
        deriv (fun q' => (S.family.metric q').inner y v v) q := by
    have hd := metricDerivAt S hS
      ⟨q, hflow ⟨(has.trans hsr.le).trans_lt hq.1, hq.2.trans_le htb⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) y (vec2 v v)) q at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hd.deriv.ge
  have htail := hz.gaussian_tail hK hg (has.trans hsr.le) hrt htb hSR R
  have hm : ν.real V ≤ ν.real (V ∩ U) + ν.real Uᶜ := by
    apply (measureReal_mono (show V ⊆ (V ∩ U) ∪ Uᶜ from fun y hy => ?_)).trans
      (measureReal_union_le _ _)
    by_cases hu : y ∈ U
    · exact Or.inl ⟨hy, hu⟩
    · exact Or.inr hu
  have hbase := actual_kernel_column_superlevel_mass S hS hK hg hflow hcarrier
    has hsr hrt.le htb hn Rmin hR x w
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (hm.trans (add_le_add le_rfl htail)) (by positivity))

end RicciFlow.VolumeDichotomy
