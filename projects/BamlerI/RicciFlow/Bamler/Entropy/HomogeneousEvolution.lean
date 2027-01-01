/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Production
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # Bounds for the actual homogeneous evolution of negative Nash entropy

The nonnegative recent source and the exact Duhamel identity give
`0 ≤ P[-N_s(cut)] ≤ -N_s(t)`. The same original kernel and reference `s`
are retained, including the terminal time. This pointwise bound does not
assert propagation of entropy convergence or change the entropy reference.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Recent production is nonnegative from the actual super-Ricci source sign.
Only interior integration times are used; the terminal source value is irrelevant. -/
theorem recentNashProduction_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s σ t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsσ : s < σ) (hσt : σ < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) : 0 ≤ recentNashProduction g K s σ t x := by
  unfold recentNashProduction
  rw [intervalIntegral.integral_of_le hσt.le, integral_Ioc_eq_integral_Ioo]
  apply integral_nonneg_of_ae
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards with r hr
  rw [hK.kernelEvolution_eq_integral (has.trans (hsσ.le.trans hr.1.le)) hr.2.le htb]
  apply integral_nonneg
  intro y
  exact (nashEntropyProduction_mem_Icc hK hg has hsσ hr.1.le
    (hr.2.trans_le htb) (fun q hq => hSR q ⟨hq.1, hq.2.trans hr.2⟩) y).1

variable [NeZero (Module.finrank ℝ E)]

/-- The actual homogeneous heat evolution lies between zero and the negative
entropy at the target, with the same original reference time throughout. -/
theorem homogeneousNashEvolution_mem_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s σ t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsσ : s < σ) (hσt : σ < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier) (x : M) :
    kernelEvolution S.family.metric K σ
      (fun y => -pointedNashEntropy S.family.metric K s σ y) t x ∈
      Icc 0 (-pointedNashEntropy S.family.metric K s t x) := by
  have hSR (r : ℝ) (hr : r ∈ Ioo s t) (y : M) (V : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric r) y V V ≤
        deriv (fun u => (S.family.metric u).inner y V V) r := by
    have h := metricDerivAt S hS ⟨r, hflow ⟨has.trans_lt hr.1, hr.2⟩⟩ y V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric r) y (vec2 V V)) r at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hN (y : M) : pointedNashEntropy S.family.metric K s σ y ≤ 0 := by
    have h := pointedNashEntropy_nonpos S hS hK hg (hσt.le.trans htb)
      (fun r hr => hflow ⟨hr.1, hr.2.trans hσt⟩)
      (fun r hr => hcarrier ⟨hr.1, hr.2.trans hσt.le⟩)
      (τ := σ - s) ⟨sub_pos.mpr hsσ, sub_le_sub_left has σ⟩ y
    simpa only [sub_sub_cancel] using h
  have hnonneg : 0 ≤ kernelEvolution S.family.metric K σ
      (fun y => -pointedNashEntropy S.family.metric K s σ y) t x := by
    rw [hK.kernelEvolution_eq_integral (has.trans hsσ.le) hσt.le htb]
    exact integral_nonneg (fun y => neg_nonneg.mpr (hN y))
  have hprod := recentNashProduction_nonneg hK hg has hsσ hσt htb hSR x
  have heq := neg_pointedNashEntropy_eq_heat_add_recent hK hg has hsσ hσt htb hSR x
  exact ⟨hnonneg, by linarith⟩

/-- Actual interval Ricci geometry produces every analytic input for the
homogeneous entropy bound on the exact admitted window `[s,t]`. -/
theorem homogeneousNashEvolution_mem_Icc_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s σ t : ℝ} (hsσ : s < σ) (hσt : σ < t) (hwindow : Icc s t ⊆ J) (x : M) :
    kernelEvolution g K σ (fun y => -pointedNashEntropy g K s σ y) t x ∈
      Icc 0 (-pointedNashEntropy g K s t x) := by
  have hst := hsσ.trans hσt
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base.metric := g }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact homogeneousNashEvolution_mem_Icc S hS (hK s t hst hwindow) hg
    le_rfl hsσ hσt le_rfl (fun _ h => h) (fun _ h => h) x

end RicciFlow.Bamler.Entropy
