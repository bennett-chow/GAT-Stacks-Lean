/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted descent in the given scalar normalization.
-/
import PositiveDeterminant
import ProperTerminalIdentification
import IncomingWitness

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

variable {V : Type*} [TopologicalSpace V] [T2Space V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]

omit [SigmaCompactSpace N] in
/-- Restrict the given lift to any open sent into the regular comparison
open. On it the scalar terminal metric is precisely the pullback of the
metric used for completion. No choice of an inverse chart is needed. -/
theorem witness_limit (D : TopologicalSpace.Opens N) (O : TopologicalSpace.Opens V)
    (i : N → V) (hi : ContMDiff II II ∞ i) (hD : ∀ x : D, i x ∈ O)
    {T : ℝ} {g : ℝ → SmoothRiemannianMetric II N} {h : ℝ → SmoothRiemannianMetric II V}
    (hT : 0 < T) (hg : ∀ t ∈ Ioo 0 T, nativeDiscPointIsometry (g t) (h t) i)
    (k : SmoothRiemannianMetric II D) (k₀ : SmoothRiemannianMetric II O)
    (hd : ∀ (x : D) (v w : TangentSpace II x),
      Tendsto (fun t => ((g t).restrictOpen D).inner x v w) (𝓝[<] T) (𝓝 (k.inner x v w)))
    (hl : nativeDiscPointLimit (fun t => (h t).restrictOpen O) k₀ T) :
    let j := fun x : D => (⟨i x, hD x⟩ : O)
    ContMDiff II II ∞ j ∧ nativeDiscPointIsometry k k₀ j := by
  intro j
  have he : i ∘ (Subtype.val : D → N) = (Subtype.val : O → V) ∘ j := rfl
  have hj : ContMDiff II II ∞ j := by
    intro x
    rw [← ContMDiffAt.subtypeVal_comp_iff, ← he]
    exact (hi.comp contMDiff_subtype_val).contMDiffAt
  refine ⟨hj, ?_⟩
  intro x v w
  have diff : (mfderiv II II i (x : N) : E →L[ℝ] E) =
      (mfderiv II II j x : E →L[ℝ] E) := by
    have eq : (mfderiv II II (i ∘ (Subtype.val : D → N)) x : E →L[ℝ] E) =
        (mfderiv II II ((Subtype.val : O → V) ∘ j) x : E →L[ℝ] E) := by rw [he]
    rw [mfderiv_comp x (hi.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)), mfderiv_subtype_val,
      mfderiv_comp x
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (hj.mdifferentiableAt (by simp)), mfderiv_subtype_val] at eq
    exact eq
  refine tendsto_nhds_unique (hd x v w) ((hl.1 (j x) _ _).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  rw [SmoothRiemannianMetric.restrictOpen_inner _ O,
    SmoothRiemannianMetric.restrictOpen_inner _ D, hg t ht x.val v w]
  change ((h t).inner (i x) : E →L[ℝ] E →L[ℝ] ℝ) _ _ =
    ((h t).inner (i x) : E →L[ℝ] E →L[ℝ] ℝ) _ _
  rw [diff]
  rfl


end MMPCheck
end
