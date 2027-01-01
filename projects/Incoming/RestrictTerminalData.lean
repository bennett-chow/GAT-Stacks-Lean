/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the incoming estimates to the common open.
-/
import OpenMeasure
import TerminalData
import TerminalOpen
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

noncomputable section
open MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The adapted volume on the smaller open is the original adapted
volume pulled back by the inclusion, with the same normalization. -/
theorem adaptedVolume_restrictOpen (D : TopologicalSpace.Opens N) [SigmaCompactSpace D]
    (h : SmoothRiemannianMetric II N) (m : N → ℝ) :
    adaptedVolume (h.restrictOpen D) (fun x : D => m x) =
      (adaptedVolume h m).comap (Subtype.val : D → N) :=
  open_measure D h m (i := id) MeasurableEmbedding.id (adaptedVolume h m)
    (Measure.comap_id _).symm

/-- Restrict the two Kähler metrics and the normalized incoming potential
to any smaller open. The comparison constants and the affine slope
are inherited from the original terminal data. -/
theorem TerminalData.restrictOpen {h k : SmoothRiemannianMetric II N} {m U : N → ℝ}
    {β σ : Form E N 2} {a c C : ℝ} (hin : TerminalData h k m U β σ a c C)
    (D : TopologicalSpace.Opens N) [SigmaCompactSpace D] :
    TerminalData (h.restrictOpen D) (k.restrictOpen D) (fun x : D => m x) (fun x : D => U x)
      (pullback (Subtype.val : D → N) contMDiff_subtype_val β)
      (pullback (Subtype.val : D → N) contMDiff_subtype_val σ) a c C := by
  obtain ⟨ha, hc, hC, hh, hk, cm, hm, hfin, ⟨M, hM⟩, ht, hu, hχ, hΘ, hR, hβ, hi, hr⟩ := hin
  refine ⟨ha, hc, hC, kahler_open h hh D, kahler_open k hk D, cm.comp continuous_subtype_val,
    fun x => hm x, ?_, ⟨M, fun x => hM x⟩, ht.comp contMDiff_subtype_val,
    hu.comp contMDiff_subtype_val, restricted_weight D h m ht σ hχ, ?_, ?_,
    open_semipos D hβ, ?_, ?_⟩
  · rw [adaptedVolume_restrictOpen]
    have := hfin
    infer_instance
  · have hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : D → N) := contMDiff_subtype_val
    rw [← HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen, hΘ, pullback_add]
    apply congrArg (pullback (Subtype.val : D → N) contMDiff_subtype_val β + ·)
    exact pullback_manifoldDdc J J contMDiff_subtype_val
      (fun y v => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) y) v) hu
  · intro x
    rw [open_density]
    exact hR x
  · have hlow := open_semipos D hi
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (c • β), pullback_add, pullback_smul, neg_one_smul,
      pullback_smul, ← sub_eq_add_neg, HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen]
      at hlow
    exact hlow
  · have hearly := open_semipos D hr
    rw [pullback_add, pullback_smul, pullback_smul] at hearly
    exact hearly

end MMPCheck
end
