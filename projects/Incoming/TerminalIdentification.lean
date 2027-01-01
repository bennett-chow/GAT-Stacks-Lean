/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import TerminalOpen
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit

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


variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

open DifferentialGeometry.Geometry.Metric
variable {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S]

variable [T2Space S]

omit [SigmaCompactSpace N] [SigmaCompactSpace V] in
/-- Identify the terminal metric with the one whose completion is
marked in the incoming theorem. The only map equality is on ordinary
regular points. The equality of tensors follows by taking both limits. -/
theorem terminal_identification (D : TopologicalSpace.Opens N) (O : TopologicalSpace.Opens V)
    (D₁ : TopologicalSpace.Opens O) (i : N → V) (hi : ContMDiff II II ∞ i)
    (c : D ≃ₘ⟮II, II⟯ S) (a : S ≃ₘ⟮II, II⟯ D₁)
    (he : ∀ x : D, i x = (a (c x)).val.val)
    {T : ℝ} {g : ℝ → SmoothRiemannianMetric II N} {h : ℝ → SmoothRiemannianMetric II V}
    (hg : nativeDiscPointTransport i h g)
    (k : SmoothRiemannianMetric II D) (k₀ : SmoothRiemannianMetric II O)
    (hd : ∀ (x : D) (v w : TangentSpace II x),
      Tendsto (fun t => ((g t).restrictOpen D).inner x v w) (𝓝[<] T) (𝓝 (k.inner x v w)))
    (hl : nativeDiscPointLimit (fun t => ((h t).restrictOpen O).restrictOpen D₁)
      (k₀.restrictOpen D₁) T) :
    let g₀ := Diffeomorph.pullbackMetricCross (k₀.restrictOpen D₁) a
    k = Diffeomorph.pullbackMetricCross g₀ c := by
  intro g₀
  have heq : i ∘ (Subtype.val : D → N) =
      (Subtype.val : O → V) ∘ (Subtype.val : D₁ → O) ∘ a ∘ c := funext he
  have he' (x : D) : (mfderiv II II i (x : N) : E →L[ℝ] E) =
      (mfderiv II II a (c x) : E →L[ℝ] E).comp (mfderiv II II c x) := by
    have hd₁ : ContMDiff II II ∞ (a ∘ c) := a.contMDiff.comp c.contMDiff
    have hd₂ : ContMDiff II II ∞ ((Subtype.val : D₁ → O) ∘ a ∘ c) :=
      contMDiff_subtype_val.comp hd₁
    have hdiff : (mfderiv II II (i ∘ (Subtype.val : D → N)) x : E →L[ℝ] E) =
        (mfderiv II II ((Subtype.val : O → V) ∘ (Subtype.val : D₁ → O) ∘ a ∘ c) x :
          E →L[ℝ] E) := by rw [heq]
    rw [mfderiv_comp x (hi.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)), mfderiv_subtype_val,
      mfderiv_comp x
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (hd₂.mdifferentiableAt (by simp)), mfderiv_subtype_val,
      mfderiv_comp x
        (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (hd₁.mdifferentiableAt (by simp)), mfderiv_subtype_val,
      mfderiv_comp x (a.contMDiff.mdifferentiableAt (by simp))
        (c.contMDiff.mdifferentiableAt (by simp))] at hdiff
    exact hdiff
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  dsimp only [g₀]
  rw [Diffeomorph.pullbackMetricCross_inner, Diffeomorph.pullbackMetricCross_inner]
  refine tendsto_nhds_unique (hd x v w) ((hl.1 (a (c x)) _ _).congr' ?_)
  refine Eventually.of_forall fun t => ?_
  dsimp only
  let p := mfderiv II II a (c x) (mfderiv II II c x v)
  let q := mfderiv II II a (c x) (mfderiv II II c x w)
  rw [SmoothRiemannianMetric.restrictOpen_inner _ D₁ _ p q,
    SmoothRiemannianMetric.restrictOpen_inner _ O _ p q,
    SmoothRiemannianMetric.restrictOpen_inner _ D _ v w, hg t x.val v w]
  have hh : ((h t).inner (i x) : E →L[ℝ] E →L[ℝ] ℝ) =
      ((h t).inner (a (c x)).val.val : E →L[ℝ] E →L[ℝ] ℝ) := by rw [he x]
  change ((h t).inner (a (c x)).val.val : E →L[ℝ] E →L[ℝ] ℝ) _ _ =
    ((h t).inner (i x) : E →L[ℝ] E →L[ℝ] ℝ) _ _
  rw [he' x, hh]
  rfl

end MMPCheck
end
