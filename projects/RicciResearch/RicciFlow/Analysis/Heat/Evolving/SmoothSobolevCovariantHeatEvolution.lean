/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SobolevDifferentiableCovariantHeatEvolution
import RicciFlow.Analysis.Sobolev.CovariantHeatAppliedClosedRegularity

/-! Smooth time dependence of the actual geometric connection heat evolution.
All time derivatives at endpoints are relative to the given interval. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual pointwise connection heat equation and all-order Sobolev continuity
imply smooth time dependence on the full closed interval. -/
theorem covariant_heat_sobolev_time_contDiffOn_Icc
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc a b))
    (q : SmoothRiemannianMetric I M)
    (U : ∀ n : ℕ, ℝ → TensorHs q 0 rank (n : ℝ))
    (hc : ∀ n, ContinuousOn (U n) (Icc a b))
    (hd : ∀ (n : ℕ) t, t ∈ Icc a b → HasDerivWithinAt (U n)
      (covariantHeatHs q (g t) rank n (V t) (U (n + 2) t)) (Icc a b) t) :
    ∀ n, ContDiffOn ℝ ∞ (U n) (Icc a b) := by
  have hfin : ∀ k : ℕ, ∀ n, ContDiffOn ℝ k (U n) (Icc a b) := by
    intro k
    induction k with
    | zero => exact fun n => contDiffOn_zero.mpr (hc n)
    | succ k ih =>
      intro n
      have hder : ContDiffOn ℝ k (derivWithin (U n) (Icc a b)) (Icc a b) := by
        apply (covariantHeatHs_apply_contDiffOn_Icc q g rank V hab hg hV n k
          (U (n + 2)) (ih (n + 2))).congr
        intro t ht
        exact (hd n t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      refine ⟨fun t ht => (hd n t ht).differentiableWithinAt, ?_, hder⟩
      intro hk
      norm_num at hk
  intro n
  rw [contDiffOn_infty]
  exact fun k => hfin k n

/-- Smooth initial covariant tensors produce an evolution smooth in every
integer Sobolev space through both time endpoints, with the actual
connection heat equation and prescribed initial value. -/
theorem exists_smooth_sobolev_covariant_heat_evolution
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))
    (q : SmoothRiemannianMetric I M) (η : SmoothCcTensor q 0 rank) :
    ∃ F : ℝ → SmoothCcTensor q 0 rank, F 0 = η ∧
      (∀ n : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs q rank (n : ℝ) (F t)) (Icc 0 b)) ∧
      ∀ (n : ℕ) t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun r => ccTensorToHs q rank (n : ℝ) (F r))
          (covariantHeatHs q (g t) rank n (V t)
            (ccTensorToHs q rank ((n + 2 : ℕ) : ℝ) (F t))) (Icc 0 b) t := by
  obtain ⟨F, hF0, hc, hd⟩ :=
    exists_sobolev_differentiable_covariant_heat_evolution g rank V hb hg hV q η
  have hs := covariant_heat_sobolev_time_contDiffOn_Icc g rank V hb hg hV q
    (fun n t => ccTensorToHs q rank (n : ℝ) (F t)) hc hd
  exact ⟨F, hF0, hs, hd⟩

end RicciFlow.Analysis.Heat
