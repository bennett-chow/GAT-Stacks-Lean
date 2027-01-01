/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Scaling
import RicciFlow.Pseudolocality.Theorems.Scaling
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling

/-!
# Unit-radius reduction with an independent available duration

The universal constants are unchanged. In particular, normalization never
shrinks the original initial radius as a function of the available duration.
These equivalences reduce the remaining proof obligation; neither side is
asserted proved in dimensions at least two.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
universe u v w
namespace RicciFlow.Pseudolocality

/-- The closed target at initial time zero and radius one; T remains arbitrary. -/
def NormalizedClosedCurvatureVolumePseudolocality (n : ℕ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type w) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M], Module.finrank ℝ E = n →
      ∀ (g : ℝ → SmoothRiemannianMetric I M) (p : M) (T : ℝ),
        0 < T → IsRicciFlowOn g (Icc 0 T) →
        InitialCurvatureVolume (g 0) p 1 δ → CurvatureVolumeEstimate g p 0 T 1 ε

/-- The complete target at initial time zero and radius one; the global bound
remains flow-dependent and is quantified after the universal constants. -/
def NormalizedCompleteCurvatureVolumePseudolocality (n : ℕ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧
    ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type w) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M], Module.finrank ℝ E = n →
      ∀ (g : ℝ → SmoothRiemannianMetric I M) (p : M) (T : ℝ),
        0 < T → IsRicciFlowOn g (Icc 0 T) →
        (∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t)) →
        UniformCurvatureBound g (Icc 0 T) →
        InitialCurvatureVolume (g 0) p 1 δ → CurvatureVolumeEstimate g p 0 T 1 ε

private theorem cv_normalization_radius {r : ℝ} (hr : 0 < r) :
    Real.sqrt (r⁻¹ ^ 2) * r = 1 := by
  rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']

/-- The affine time map carries precisely the scaled closed physical slab back. -/
theorem parabolic_closed_slab_subset {a T c : ℝ} (hc : 0 < c) :
    Icc 0 (c * T) ⊆ (fun s => a + s / c) ⁻¹' Icc a (a + T) := by
  intro s hs
  have hl := div_nonneg hs.1 hc.le
  have hu : s / c ≤ T := (div_le_iff₀ hc).mpr (by simpa only [mul_comm T c] using hs.2)
  exact ⟨by linarith, by linarith⟩

/-- Closed curvature-volume pseudolocality is equivalent to the unit-radius
version with arbitrary duration, for exactly the same universal constants. -/
theorem closedCurvatureVolumePseudolocality_iff_normalized {n : ℕ} :
    ClosedCurvatureVolumePseudolocality.{u,v,w} n ↔
      NormalizedClosedCurvatureVolumePseudolocality.{u,v,w} n := by
  constructor
  · rintro ⟨ε, δ, hε, hε1, hδ, hδ1, h⟩
    refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
    intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p T hT hg hi
    exact h E H I M hdim g p 0 T 1 hT zero_lt_one (by simpa only [zero_add] using hg) hi
  · rintro ⟨ε, δ, hε, hε1, hδ, hδ1, h⟩
    refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
    intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p a T r hT hr hg hi
    let c := r⁻¹ ^ 2
    have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
    let ĝ := fun s => scaleMetric c hc (g (a + s / c))
    have hg' : IsRicciFlowOn ĝ (Icc 0 (c * T)) :=
      (hg.parabolic c hc a).mono (parabolic_closed_slab_subset hc)
    have hi' : InitialCurvatureVolume (ĝ 0) p 1 δ := by
      simpa only [ĝ, zero_div, add_zero, c, cv_normalization_radius hr] using
        hi.scaleMetric c hc
    have hb := h E H I M hdim ĝ p (c * T) (mul_pos hc hT) hg' hi'
    apply curvatureVolumeEstimate_of_parabolic c hc
    simpa only [c, cv_normalization_radius hr] using hb

/-- The complete version has the same normalization, retaining completeness
and its flow-dependent global cap only on the actual available slab. -/
theorem completeCurvatureVolumePseudolocality_iff_normalized {n : ℕ} :
    CompleteCurvatureVolumePseudolocality.{u,v,w} n ↔
      NormalizedCompleteCurvatureVolumePseudolocality.{u,v,w} n := by
  constructor
  · rintro ⟨ε, δ, hε, hε1, hδ, hδ1, h⟩
    refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
    intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p T hT hg hcomplete hbound hi
    exact h E H I M hdim g p 0 T 1 hT zero_lt_one
      (by simpa only [zero_add] using hg) (by simpa only [zero_add] using hcomplete)
      (by simpa only [zero_add] using hbound) hi
  · rintro ⟨ε, δ, hε, hε1, hδ, hδ1, h⟩
    refine ⟨ε, δ, hε, hε1, hδ, hδ1, ?_⟩
    intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p a T r hT hr hg hcomplete hbound hi
    let c := r⁻¹ ^ 2
    have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
    let ĝ := fun s => scaleMetric c hc (g (a + s / c))
    have hdom := parabolic_closed_slab_subset (a := a) (T := T) hc
    have hg' : IsRicciFlowOn ĝ (Icc 0 (c * T)) := (hg.parabolic c hc a).mono hdom
    have hi' : InitialCurvatureVolume (ĝ 0) p 1 δ := by
      simpa only [ĝ, zero_div, add_zero, c, cv_normalization_radius hr] using
        hi.scaleMetric c hc
    have hc' : ∀ s ∈ Icc 0 (c * T), RiemannianMetricComplete (ĝ s) :=
      fun s hs => (hcomplete _ (hdom hs)).scaleMetric c hc
    obtain ⟨C, hC, hCb⟩ := hbound.parabolic c hc a
    have hb' : UniformCurvatureBound ĝ (Icc 0 (c * T)) :=
      ⟨C, hC, fun s hs x => hCb s (hdom hs) x⟩
    have hb := h E H I M hdim ĝ p (c * T) (mul_pos hc hT) hg' hc' hb' hi'
    apply curvatureVolumeEstimate_of_parabolic c hc
    simpa only [c, cv_normalization_radius hr] using hb

end RicciFlow.Pseudolocality
