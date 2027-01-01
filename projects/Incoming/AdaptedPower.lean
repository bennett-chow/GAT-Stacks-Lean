/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import TerminalMoments
import SliceDescent
import OriginalDiscPhysicalDensitySources

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

/-- Transfer an integrable function by literal restriction of both the
function and the background metric. The open need not have full volume. -/
theorem integrable_on_open_metric (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (h : SmoothRiemannianMetric II N) {F : N → ℝ}
    (hint : Integrable F (riemannianVolumeMeasure II N h)) :
    Integrable (fun x : D => F x) (riemannianVolumeMeasure II D (h.restrictOpen D)) := by
  have hmap : Integrable F ((riemannianVolumeMeasure II D (h.restrictOpen D)).map
      (Subtype.val : D → N)) := by
    rw [map_riemannianVolumeMeasure_restrictOpen h D]
    exact hint.mono_measure Measure.restrict_le_self
  exact hmap.comp_measurable (continuous_subtype_val.measurable)

open FCapacityDistinctPrimeDensity FCapacityDistinctPrimeDensity.Proof

set_option maxHeartbeats 700000 in
-- Match the centered resolution charts with the physical density statement.
/-- Use the very same simple normal crossing functions as in the
incoming scalar statement. One exponent works on every smaller open. -/
theorem adapted_power [CompactSpace N] [Nontrivial E] {δ L : Type*}
    [Fintype δ] [TopologicalSpace L]
    {Ω : TopologicalSpace.Opens N} [SigmaCompactSpace Ω]
    {n : ℕ} {α : δ → ℝ} {mem : N → δ → Prop} {regular : Ω → Prop}
    {q : N → L} {c : N → OpenPartialHomeomorph N E} {H : N → E → ℝ}
    {A B χ : Form E Ω 2} {T : ℝ} {g : ℝ → SmoothRiemannianMetric II Ω}
    {f ν : ℝ → C^∞⟮II, Ω; ℝ⟯} {h : SmoothRiemannianMetric II N}
    {W : Ω → ℝ} {Ψ : L → ℝ}
    (hw : ResolvedTerminal Ω n α mem regular q c H A B χ T g f ν h W Ψ)
    (hn : Module.finrank ℂ E = n + 2) (ha : ∀ i, -1 < α i)
    (hm : ∀ y, y ∈ Ω ↔ ∀ i, mem y i) :
    riemannianVolumeMeasure II N h (Ω : Set N)ᶜ = 0 ∧
    ∃ p : ℝ, 1 < p ∧
      Integrable (fun x => W x ^ p) (riemannianVolumeMeasure II Ω (h.restrictOpen Ω)) ∧
      ∀ D : TopologicalSpace.Opens Ω, ∀ [SigmaCompactSpace D],
        Integrable (fun x : D => W x ^ p)
          (riemannianVolumeMeasure II D ((h.restrictOpen Ω).restrictOpen D)) := by
  obtain ⟨_, _, ⟨r, R, cr, br, cR, pR, hW, chart⟩, _, _, _, _, pw, _⟩ := hw
  obtain ⟨p, hp, hall⟩ := native_disc_adapted_lp h isCompact_univ α ha
  obtain ⟨null, lp⟩ := hall r R (fun i => (cr i).continuous) cR.continuous pR n hn chart
  let F := FCapacityDistinctPrimeDensity.density (fun i y => r y i) α R
  have he (x : Ω) : F x = W x :=
    (density_eq_product_of_pos (fun i y => r y i) α R x.val
      fun i => (br x i).2.2.mpr ((hm x).mp x.property i)).trans (hW x).symm
  have pos : 0 < p := lt_trans zero_lt_one hp.1
  have hi := lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal pos.le] at hi
  have ho : Integrable (fun x => W x ^ p)
      (riemannianVolumeMeasure II Ω (h.restrictOpen Ω)) := by
    refine (integrable_on_open_metric Ω h hi).congr (ae_of_all _ fun x => ?_)
    change ‖F x.val‖ ^ p = W x ^ p
    rw [he, Real.norm_of_nonneg (pw x).le]
  refine ⟨measure_mono_null ?_ null, p, hp.1, ho, fun D _ =>
    integrable_on_open_metric D (h.restrictOpen Ω) ho⟩
  intro y hy
  by_contra hne
  apply hy
  apply (hm y).mpr
  intro i
  exact (br y i).2.2.mp (lt_of_le_of_ne (br y i).1
    (fun e => hne ⟨i, e.symm⟩))


end MMPCheck
end
