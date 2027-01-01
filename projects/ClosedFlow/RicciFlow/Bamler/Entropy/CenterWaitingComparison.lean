/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-!
# Center entropy comparison after an actual waiting time

The earlier half of the waiting interval produces its scalar lower bound.
Ordered common-slice Nash comparison then compares the center's entropy to
the original terminal entropy, extended by zero at zero scale. Every kernel,
volume and metric reference is unchanged, including when the center time
equals the terminal time.

This is actual-Ricci support for the slice-volume argument of Bamler I,
arXiv:2008.07093v3, `Thm_parab_time_slice_vol`. It does not close the printed
Section 9 super-Ricci scope discrepancy.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine waiting interval compares the entropy at an actual center with
the original terminal entropy. At zero terminal gap the latter is its
continuous zero-scale extension. No scalar or entropy estimate is assumed. -/
theorem pointedNashEntropy_center_le_of_waiting_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hδ : 0 < δ) (hpast : a ≤ s - 2 * δ) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E)
    {x z : M} (hz : IsHnCenter S.family.metric K x t s z) :
    pointedNashEntropy S.family.metric K (s - δ) s z ≤
      (Function.update
        (fun τ => pointedNashEntropy S.family.metric K (t - τ) t x) 0 0) (t - s) +
      Real.sqrt ((Module.finrank ℝ E : ℝ) / δ) *
        Real.sqrt (Hn (Module.finrank ℝ E) * (t - s)) +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + (t - s) / δ) := by
  classical
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨x⟩ }
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let : PseudoMetricSpace M := (S.family.metric s).toPseudoMetricSpace
  let n : ℝ := Module.finrank ℝ E
  have hqs : s - 2 * δ < s - δ := by linarith only [hδ]
  have hσs : s - δ < s := sub_lt_self s hδ
  have haσ : a ≤ s - δ := hpast.trans hqs.le
  have has : a ≤ s := haσ.trans hσs.le
  have hsb : s ≤ b := hz.1.trans htb
  have hR (y : M) : -n / (2 * δ) ≤ metricScalarAt (S.family.metric (s - δ)) y := by
    have hh := scalar_lower_bound_from_earlier_slice S hS hqs
      (fun q hq => hcarrier ⟨hpast.trans hq.1, hq.2.trans (hσs.le.trans hsb)⟩)
      (fun q hq => hflow ⟨hpast.trans_lt hq.1, hq.2.trans_le (hσs.le.trans hsb)⟩) y
    rw [show (s - δ) - (s - 2 * δ) = δ by ring] at hh
    exact hh.le
  have hc := pointedNashEntropy_comparison S hS hK hg hflow hcarrier
    haσ hσs le_rfl hz.1 hsb htb hn (-n / (2 * δ)) hR z x
  have hd : conjugateKernelProbability S.family.metric K hK
      (haσ.trans hσs.le) le_rfl hsb z = (Measure.dirac z).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self S.family.metric K s z
  rw [hd] at hc
  have hw := hz.wassersteinOne_dirac_le hK has htb
  have hcompare := hc.trans (add_le_add
    (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)) le_rfl)
  have hcoefficient :
      n / (2 * (s - (s - δ))) - (-n / (2 * δ)) = n / δ := by
    rw [sub_sub_cancel]
    field_simp [hδ.ne']
    ring
  have hratio : (t - (s - δ)) / (s - (s - δ)) = 1 + (t - s) / δ := by
    rw [sub_sub_cancel]
    field_simp [hδ.ne']
    ring
  rw [hcoefficient, hratio] at hcompare
  have hscale := antitoneOn_update_pointedNashEntropy S hS hK hg htb
    (fun q hq => hflow ⟨hq.1, hq.2.trans_le htb⟩)
    (fun q hq => hcarrier ⟨hq.1, hq.2.trans htb⟩) x
    (show t - s ∈ Icc 0 (t - a) from
      ⟨sub_nonneg.mpr hz.1, by linarith only [has]⟩)
    (show t - (s - δ) ∈ Icc 0 (t - a) from
      ⟨(sub_pos.mpr (hσs.trans_le hz.1)).le, by linarith only [haσ]⟩)
    (show t - s ≤ t - (s - δ) by linarith only [hδ])
  rw [Function.update_of_ne (sub_pos.mpr (hσs.trans_le hz.1)).ne',
    sub_sub_cancel] at hscale
  linarith only [hcompare, hscale]

end RicciFlow.Bamler.Entropy
