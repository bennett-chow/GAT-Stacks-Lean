/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted use of Peng Lu's smooth truncation on a smaller common open.
-/
import OriginalDiscCurrentCutSources
import PositivePoles

/-! # Smooth tests in a fixed background on the whole resolution

The potential need only be regular on the retained open. Fix one
positive time. The bound and the additive constant below may depend
on that time, since the cutoff parameter is sent to zero first.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent Set
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm (pullback)
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology
open private lift_cut from OriginalDiscCurrentCutSources
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
local notation "II" => 𝓘(ℝ, E)

/-- Extend compactly supported cutoffs by zero. A single background H
works for every time when it dominates the affine segment. -/
theorem regular_approximation (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω] (hd : Dense (Ω : Set M))
    (H : Form E M 2) (hc : IsClosedReal11 H)
    (f L : C^∞⟮II, Ω; ℝ⟯) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C)
    (hn : ∀ x, L x ≤ 0) (hk : ∀ z : ℝ, IsCompact {x | z ≤ L x}) :
    let A := pullback (Subtype.val : Ω → M) contMDiff_subtype_val H
    (∀ x, SemiposAt A x) →
    (∀ x, SemiposAt (A + manifoldDdc J f f.contMDiff) x) →
    (∀ x, SemiposAt (A + manifoldDdc J L L.contMDiff) x) →
    ∃ (d : ℝ) (w : ℝ → C^∞⟮II, M; ℝ⟯),
      (∀ a ∈ Ioc (0 : ℝ) 1, (∀ x : Ω, |w a x - d| ≤ C + 2) ∧
        IsSemipositive11 (H + manifoldDdc J (w a) (w a).contMDiff)) ∧
      ∀ x : Ω, Tendsto (fun a => w a x - d) (𝓝[>] 0) (𝓝 (f x)) := by
  intro A ha hf hl
  obtain ⟨d, V, _, hv, ht⟩ :=
    native_disc_current_cut (h.restrictOpen Ω) (kahler_open h hh Ω)
      A f L C hC hb hn hk ha hf hl
  have extend (a : ℝ) : ∃ w : C^∞⟮II, M; ℝ⟯, a ∈ Ioc (0 : ℝ) 1 →
      (∀ x : Ω, w x = V a x) ∧ IsSemipositive11 (H + manifoldDdc J w w.contMDiff) := by
    by_cases ha' : a ∈ Ioc (0 : ℝ) 1
    · obtain ⟨w, _, he, hw⟩ := lift_cut Ω (fun x => mem_closure_iff_frequently.mp (hd x))
        H hc (V a) (hv a ha').1 (hv a ha').2.2
      exact ⟨w, fun _ => ⟨he, hw⟩⟩
    exact ⟨0, fun hh' => (ha' hh').elim⟩
  choose w hw using extend
  refine ⟨d, w, ?_, ?_⟩
  · intro a ha'
    refine ⟨?_, (hw a ha').2⟩
    intro x
    rw [(hw a ha').1 x]
    exact (hv a ha').2.1 x
  intro x
  apply (ht x).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha'
  rw [(hw a ha').1 x]

end MMPCheck
end
