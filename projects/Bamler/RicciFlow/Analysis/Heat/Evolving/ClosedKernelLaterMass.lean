/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Parabolic.CompactExponentialBound

/-! # Later-volume mass of the actual closed kernel -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual adjoint evolution of terminal constant one is bounded by the
exponential of the volume-rate upper bound. The bound includes the earliest
original time and final original pole time. -/
theorem closed_kernel_later_mass_le_exp
    (g : ℝ → SmoothRiemannianMetric I M) {K : KernelFunction M} {a b C s t : ℝ}
    (hA : Pseudolocality.AdjointTerminalDataLaw g K a b)
    (hvol : ∀ r ∈ Icc a b, ∀ x : M, volumeRateWithin g a b r x ≤ C)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    (∫ x, K x t y s ∂sliceVolume g t) ≤ Real.exp (C * (t - s)) := by
  let u : ℝ → M → ℝ := fun r x => Pseudolocality.adjointEvolution g K t (fun _ => 1) (-r) x
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨fun r => g (-r), fun r => LeviCivita (g (-r)),
      fun r => LeviCivita_isMetricCompatible (g (-r))⟩
  have hat : a < t := has.trans_lt hst
  have hd := hA t ⟨hat, htb⟩ (fun _ => 1) continuous_const
  have htime (r : ℝ) (hr : r ∈ Ioo (-t) (-a)) (x : M) :
      HasDerivAt (fun q => u q x)
        (laplacianAt G r (u r) x + volumeRateWithin g a b (-r) x * u r x) r := by
    have hr' : -r ∈ Ioo a t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hh := (hd.2.2.1 (-r) ⟨hr'.1.le, hr'.2⟩ x).hasDerivAt
      (Icc_mem_nhds hr'.1 hr'.2)
    convert hh.comp r (hasDerivAt_neg r) using 1
    · rfl
    · dsimp only [u, G, laplacianAt, sliceLaplacian]
      ring
  have hc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc (-t) (-a) ×ˢ univ) := by
    apply hd.1.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    intro p hp
    change (-p.1, p.2) ∈ Icc a t ×ˢ univ
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  have hsmooth (r : ℝ) (hr : r ∈ Ioo (-t) (-a)) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (u r) := by
    exact (hd.2.2.2.2 contMDiff_const).of_le (by decide) |>.comp_contMDiff
      ((contMDiff_const (c := -r)).prodMk contMDiff_id)
      (fun _ => ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, mem_univ _⟩)
  have hbound := RicciFlow.Analysis.Parabolic.compact_potential_subsolution_le_exp
    G (-t) (-a) C (fun r x => -volumeRateWithin g a b (-r) x) u hc hsmooth
    (fun r hr x => (htime r hr x).differentiableAt)
    (fun r hr x => neg_le_neg (hvol (-r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ x))
    (fun r hr x => by rw [(htime r hr x).deriv]; ring_nf; exact le_rfl)
    (fun x => by simp [u, Pseudolocality.adjointEvolution])
  have h := hbound (-s) ⟨neg_le_neg hst.le, neg_le_neg has⟩ y
  simpa only [u, neg_neg, Pseudolocality.adjointEvolution, ite_eq_right hst.ne, mul_one,
    sub_neg_eq_add, neg_add_eq_sub] using h

end RicciFlow.Analysis.Heat.Evolving
