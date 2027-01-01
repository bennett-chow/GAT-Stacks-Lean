/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashUniform
import RicciFlow.Bamler.Entropy.NashLowerTransport

/-! # Uniform kernel bounds from entropy, curvature, and time-gap budgets -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A positive lower time gap and Nash lower bound turn the actual
entropy-normalized estimate into a uniform pointwise kernel bound. -/
theorem kernel_le_of_entropy_lower_gap
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T R Y κ m : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b) (hn : 0 < Module.finrank ℝ E)
    (hR : ∀ x, R ≤ metricScalarAt (S.base.metric t) x)
    (hκ : 0 ≤ κ) (hdeficit : -R * (T - t) ≤ κ) (hm : 0 < m) (hgap : m ≤ T - t)
    (p : M) (hN : -Y ≤ pointedNashEntropy S.base.metric K t T p) (x : M) :
    K p T x t ≤ kernelBound (Module.finrank ℝ E) κ /
      m ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp Y := by
  let n := Module.finrank ℝ E
  have hh := kernel_normalized_le_universal S hS hK hg hflow hcarrier hat htT hTb
    hn R hR κ hκ hdeficit T ⟨htT, le_rfl⟩ p x
  rw [abs_of_pos (hK.positive t T hat htT hTb p x)] at hh
  have hp := Real.rpow_pos_of_pos hm ((n : ℝ) / 2)
  have hpow := Real.rpow_le_rpow hm.le hgap (show 0 ≤ (n : ℝ) / 2 by positivity)
  have hcoef := mul_le_mul hpow (Real.exp_le_exp.mpr hN) (Real.exp_pos _).le
    (Real.rpow_pos_of_pos (sub_pos.mpr htT) ((n : ℝ) / 2)).le
  have hb := (mul_le_mul_of_nonneg_right hcoef (hK.positive t T hat htT hTb p x).le).trans hh
  have hd : K p T x t ≤ kernelBound n κ / (m ^ ((n : ℝ) / 2) * Real.exp (-Y)) :=
    (le_div_iff₀ (mul_pos hp (Real.exp_pos _))).mpr (by simpa only [mul_comm] using hb)
  calc
    _ ≤ _ := hd
    _ = _ := by
      rw [Real.exp_neg]
      field_simp
      dsimp only [n]
      ring

/-- One entropy lower bound at the initial reference and uniform scalar
and terminal-gap budgets control the kernel throughout an ordered band. -/
theorem kernel_le_on_interval_of_entropy_lower
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b u v T R Y κ m : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hau : a ≤ u) (hvT : v < T) (hTb : T ≤ b) (hn : 0 < Module.finrank ℝ E)
    (hR : ∀ t ∈ Icc u v, ∀ x, R ≤ metricScalarAt (S.base.metric t) x)
    (hκ : 0 ≤ κ) (hdeficit : ∀ t ∈ Icc u v, -R * (T - t) ≤ κ)
    (hm : 0 < m) (hgap : m ≤ T - v)
    (p : M) (hN : -Y ≤ pointedNashEntropy S.base.metric K u T p) :
    ∀ t ∈ Icc u v, ∀ x, K p T x t ≤ kernelBound (Module.finrank ℝ E) κ /
      m ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp Y := by
  intro t ht x
  have htT := ht.2.trans_lt hvT
  have hNt := pointedNashEntropy_ge_of_reference_le S hS hK hg hTb
    (fun z hz => hflow ⟨hz.1, hz.2.trans_le hTb⟩)
    (fun z hz => hcarrier ⟨hz.1, hz.2.trans hTb⟩) hn hau ht.1 htT p hN
  exact kernel_le_of_entropy_lower_gap S hS hK hg hflow hcarrier (hau.trans ht.1) htT
    hTb hn (hR t ht) hκ (hdeficit t ht) hm
    (hgap.trans (sub_le_sub_left ht.2 T)) p hNt x

end RicciFlow.Bamler.Entropy
