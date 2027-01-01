/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.TimeDerivative
import DifferentialGeometry.Bundle.PartialMfderiv.TimeDerivative

/-! A jointly smooth bundle coefficient has a jointly smooth time derivative
relative to a time set with unique derivatives, including closed intervals. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

private abbrev compatibleFiberNorm (b c : ℕ) (x : M) :
    NormedAddCommGroup (TensorRSSpace b c I x) :=
  let N := tensorRSSpaceNormedAddCommGroup (I := I) b c x
  { N with
    toMetricSpace := N.toMetricSpace.replaceTopology
      (tensorRSSpaceContinuousLinearEquiv (I := I) b c x).toHomeomorph.isInducing.eq_induced }

/-- Construct the actual time derivative of a smooth bundle coefficient.
Both joint smoothness and the derivative identity hold on the supplied time
set; values outside it are immaterial and are chosen to be zero. -/
theorem exists_timeDerivCc_within
    (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : ℝ → SmoothCcTensor g b c) {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1 ((Φ p.2).toSection p.1))
      (univ ×ˢ S)) :
    ∃ dΦ : ℝ → SmoothCcTensor g b c,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
          (E := fun x : M => TensorRSSpace b c I x) p.1 ((dΦ p.2).toSection p.1))
        (univ ×ˢ S) ∧
      ∀ t ∈ S, ∀ x : M,
        HasDerivWithinAt (fun r => TensorRSSpace.toModel ((Φ r).toSection x))
          (TensorRSSpace.toModel ((dΦ t).toSection x)) S t := by
  classical
  let : ∀ x : M, NormedAddCommGroup (TensorRSSpace b c I x) := compatibleFiberNorm b c
  let : ∀ x : M, NormedSpace ℝ (TensorRSSpace b c I x) :=
    fun x =>
      { toModule := tensorRSSpaceModule b c x
        norm_smul_le := by
          intro a v
          change ‖tensorRSSpaceContinuousLinearEquiv (I := I) b c x (a • v)‖ ≤
            ‖a‖ * ‖tensorRSSpaceContinuousLinearEquiv (I := I) b c x v‖
          rw [map_smul]
          exact norm_smul_le a _ }
  let d : ℝ → ∀ x : M, TensorRSSpace b c I x :=
    fun t x => derivWithin (fun r => (Φ r).toSection x) S t
  have hswap : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (p.2, p.1)) (S ×ˢ univ) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  have ht := hjoint.comp hswap (fun _ hp => ⟨hp.2, hp.1⟩)
  have hd := ContMDiffOn.fiberwise_time_derivWithin (I := I)
    (F := TensorRSModel b c ℝ E) (V := fun x : M => TensorRSSpace b c I x)
    (f := fun t x => (Φ t).toSection x) ht hS (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hback : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : M × ℝ => (p.2, p.1)) (univ ×ˢ S) :=
    contMDiffOn_snd.prodMk contMDiffOn_fst
  have hdjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun x : M => TensorRSSpace b c I x) p.1 (d p.2 p.1)) (univ ×ˢ S) :=
    hd.comp hback (fun _ hp => ⟨hp.2, hp.1⟩)
  have hs (t : ℝ) (ht : t ∈ S) :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (TensorRSModel b c ℝ E)
          (E := fun y : M => TensorRSSpace b c I y) x (d t x)) := by
    have hh := hdjoint.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun x (_ : x ∈ (univ : Set M)) => ⟨mem_univ x, ht⟩)
    exact contMDiffOn_univ.mp hh
  let dΦ : ℝ → SmoothCcTensor g b c := fun t =>
    if ht : t ∈ S then
      { toSection := ⟨fun x => d t x, hs t ht⟩
        hasCompactSupport := HasCompactSupport.of_compactSpace _ }
    else 0
  have he (t : ℝ) (ht : t ∈ S) (x : M) : (dΦ t).toSection x = d t x := by
    simp only [dΦ, dite_eq_left ht]
    rfl
  refine ⟨dΦ, hdjoint.congr (fun p hp => by simp only [he p.2 hp.2]), ?_⟩
  intro t hts x
  have hc := ContMDiffWithinAt.fiberwise_time_contDiffWithinAt (I := I)
    (F := TensorRSModel b c ℝ E) (V := fun x : M => TensorRSSpace b c I x)
    (f := fun t x => (Φ t).toSection x) (ht (t, x) ⟨hts, mem_univ x⟩)
    (u := univ) (mem_univ x)
  have hD := (hc.differentiableWithinAt (by simp)).hasDerivWithinAt
  have hmodel := (tensorRSSpaceContinuousLinearEquiv (I := I) b c x).toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivWithinAt t hD
  simpa only [he t hts x, Function.comp_def, d, TensorRSSpace.toModel,
    ContinuousLinearEquiv.coe_coe] using hmodel

end RicciFlow.Analysis.Sobolev
