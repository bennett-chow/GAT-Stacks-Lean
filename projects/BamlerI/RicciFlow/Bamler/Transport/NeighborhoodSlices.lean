/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Analysis.Heat.Evolving.TransportContinuity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Actual transport-neighborhood slices

Every fixed-time slice is open, including at the initial Dirac face.
Under the super-Ricci inequality the distance to a fixed kernel measure is
one-Lipschitz in the actual metric of the moving pole. Thus thickening a
slice only increases its transport-radius parameter.

These facts support the slice-volume argument in Bamler I,
arXiv:2008.07093v3, Section 9. No volume estimate or actual Ricci equation is
assumed. The continuity statement needs no super-Ricci inequality.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
  (hK : IsEvolvingHeatKernel g a b K)

/-- At a fixed admissible time, transport distance is continuous in the
moving pole, even when that time is the common Dirac reference. -/
theorem continuous_distanceAt (p : SlabPoint M a b) {s : ℝ}
    (has : a ≤ s) (hsp : s ≤ p.2.1) (t : Icc a b) (hst : s ≤ t.1) :
    Continuous (fun y : M => distanceAt g K hK p (y, t) has hsp hst) := by
  have h := hK.continuous_conjugateKernelDistance has hsp p.2.2.2 p.1
  exact h.comp (f := fun y : M => (y, (⟨t.1, hst, t.2.2⟩ : Icc s b)))
    (continuous_id.prodMk continuous_const)

/-- Each fixed-time slice is open. Invalid time parameters give the empty
slice, so no positivity or admissibility premise is needed here. -/
theorem isOpen_transportNeighborhood_slice (p : SlabPoint M a b)
    (A Tminus Tplus : ℝ) (t : Icc a b) :
    IsOpen {y : M | (y, t) ∈ transportNeighborhood g K hK p A Tminus Tplus} := by
  by_cases has : a ≤ p.2.1 - Tminus
  · by_cases hsp : p.2.1 - Tminus ≤ p.2.1
    · by_cases hst : p.2.1 - Tminus ≤ t.1
      · by_cases ht : t.1 ≤ p.2.1 + Tplus
        · have he :
              {y : M | (y, t) ∈ transportNeighborhood g K hK p A Tminus Tplus} =
                {y : M | distanceAt g K hK p (y, t) has hsp hst < A} := by
            ext y
            simp only [transportNeighborhood, mem_ofPred_eq]
            exact ⟨fun ⟨_, _, _, _, hd⟩ => hd, fun hd => ⟨has, hsp, hst, ht, hd⟩⟩
          rw [he]
          exact isOpen_lt (continuous_distanceAt hK p has hsp t hst) continuous_const
        · have he :
              {y : M | (y, t) ∈ transportNeighborhood g K hK p A Tminus Tplus} = ∅ := by
            ext y
            exact iff_false_intro (fun ⟨_, _, _, h, _⟩ => ht h)
          rw [he]
          exact isOpen_empty
      · have he :
            {y : M | (y, t) ∈ transportNeighborhood g K hK p A Tminus Tplus} = ∅ := by
          ext y
          exact iff_false_intro (fun ⟨_, _, h, _⟩ => hst h)
        rw [he]
        exact isOpen_empty
    · have he :
          {y : M | (y, t) ∈ transportNeighborhood g K hK p A Tminus Tplus} = ∅ := by
        ext y
        exact iff_false_intro (fun ⟨_, h, _⟩ => hsp h)
      rw [he]
      exact isOpen_empty
  · have he :
        {y : M | (y, t) ∈ transportNeighborhood g K hK p A Tminus Tplus} = ∅ := by
      ext y
      exact iff_false_intro (fun ⟨h, _⟩ => has h)
    rw [he]
    exact isOpen_empty

/-- Super-Ricci contraction gives one-Lipschitz dependence on the moving
pole in its own actual time metric. The reference and moving time may agree. -/
theorem lipschitzWith_distanceAt [I.Boundaryless]
    (hg : MetricFamilyLocallySmoothOn g a b) (p : SlabPoint M a b) {s : ℝ}
    (has : a ≤ s) (hsp : s ≤ p.2.1) (t : Icc a b) (hst : s ≤ t.1)
    (hSR : ∀ q ∈ Ioo s t.1, ∀ (y : M) (v : TangentSpace I y),
      -2 * ricciTensor (g q) y v v ≤ deriv (fun u => (g u).inner y v v) q) :
    letI : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
    LipschitzWith 1 (fun y : M => distanceAt g K hK p (y, t) has hsp hst) := by
  let : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have hd := hK.conjugateKernelDistance_mono hg has hst le_rfl t.2.2 le_rfl t.2.2 hSR y z
  rw [conjugateKernelDistance_same_time] at hd
  have ht₁ := distanceAt_triangle g K hK p (z, t) (y, t) has hsp hst hst
  have ht₂ := distanceAt_triangle g K hK p (y, t) (z, t) has hsp hst hst
  rw [distanceAt_comm g K hK (z, t) (y, t)] at ht₁
  change distanceAt g K hK (y, t) (z, t) has hst hst ≤ dist y z at hd
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_le.mpr ⟨by linarith only [ht₂, hd], by linarith only [ht₁, hd]⟩

/-- Thickening an actual time slice increases only the transport radius.
The metric used for thickening is exactly the metric at that slice time. -/
theorem thickening_transportNeighborhood_slice_subset [I.Boundaryless]
    (hg : MetricFamilyLocallySmoothOn g a b) (p : SlabPoint M a b)
    (A Tminus Tplus R : ℝ) (t : Icc a b)
    (hSR : ∀ q ∈ Ioo a b, ∀ (y : M) (v : TangentSpace I y),
      -2 * ricciTensor (g q) y v v ≤ deriv (fun u => (g u).inner y v v) q) :
    letI : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
    Metric.thickening R {y : M | (y, t) ∈ transportNeighborhood g K hK p A Tminus Tplus} ⊆
      {y : M | (y, t) ∈ transportNeighborhood g K hK p (A + R) Tminus Tplus} := by
  let : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
  intro z hz
  obtain ⟨y, ⟨has, hsp, hst, ht, hy⟩, hzy⟩ := Metric.mem_thickening_iff.mp hz
  refine ⟨has, hsp, hst, ht, ?_⟩
  have hl := lipschitzWith_distanceAt hK hg p has hsp t hst
    (fun q hq => hSR q ⟨has.trans_lt hq.1, hq.2.trans_le t.2.2⟩)
  have hd := hl.dist_le_mul z y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at hd
  have hdiff := (le_abs_self _).trans hd
  linarith only [hdiff, hy, hzy]

end RicciFlow.Bamler.Transport
