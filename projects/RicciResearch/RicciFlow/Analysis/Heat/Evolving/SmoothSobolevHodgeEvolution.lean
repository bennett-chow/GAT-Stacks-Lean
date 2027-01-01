/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SobolevDifferentiableHodgeEvolution
import RicciFlow.Analysis.Sobolev.HodgeAppliedClosedRegularity
import RicciFlow.Analysis.Sobolev.CovectorJointRegularity

/-! Jointly smooth closed-interval evolution of actual cotangent fields.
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

/-- The actual pointwise Hodge equation and all-order Sobolev continuity
imply smooth time dependence on the full closed interval. -/
theorem hodge_sobolev_time_contDiffOn_Icc
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ Icc a b))
    (hflow : ∀ r ∈ Icc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc a b) r)
    (q : SmoothRiemannianMetric I M)
    (U : ∀ n : ℕ, ℝ → TensorHs q 0 1 (n : ℝ))
    (hc : ∀ n, ContinuousOn (U n) (Icc a b))
    (hd : ∀ (n : ℕ) t, t ∈ Icc a b → HasDerivWithinAt (U n)
      (hodgeOneFormHs q (g t) n (U (n + 2) t)) (Icc a b) t) :
    ∀ n, ContDiffOn ℝ ∞ (U n) (Icc a b) := by
  have hfin : ∀ k : ℕ, ∀ n, ContDiffOn ℝ k (U n) (Icc a b) := by
    intro k
    induction k with
    | zero => exact fun n => contDiffOn_zero.mpr (hc n)
    | succ k ih =>
      intro n
      have hder : ContDiffOn ℝ k (derivWithin (U n) (Icc a b)) (Icc a b) := by
        apply (hodgeOneFormHs_apply_contDiffOn_Icc_of_flow q g hab hg hflow n k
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

/-- Construct actual covectors jointly smooth in space and time on the
original closed Ricci-flow interval, with the prescribed smooth initial
value and the actual Hodge equation in every Sobolev space. -/
theorem exists_smooth_sobolev_hodge_evolution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    (q : SmoothRiemannianMetric I M) (η : SmoothCcTensor q 0 1) :
    ∃ F : ℝ → SmoothCcTensor q 0 1, F 0 = η ∧
      (∀ n : ℕ, ContinuousOn (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Icc 0 b)) ∧
      (∀ n : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Icc 0 b)) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z : M × ℝ => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) z.1
          (cotangentToCLM ((F z.2).toSection z.1 (unitZeroSec (I := I) z.1))))
        (univ ×ˢ Icc 0 b) ∧
      ∀ (n : ℕ) t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun r => ccTensorToHs q 1 (n : ℝ) (F r))
          (hodgeOneFormHs q (g t) n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F t))) (Icc 0 b) t := by
  obtain ⟨F, hF0, hc, hd⟩ := exists_sobolev_differentiable_hodge_evolution g hb hg hflow q η
  have hs := hodge_sobolev_time_contDiffOn_Icc g hb hg hflow q
    (fun n t => ccTensorToHs q 1 (n : ℝ) (F t)) hc hd
  exact ⟨F, hF0, hc, hs, contMDiffOn_covector_of_ccTensorToHs q (Icc 0 b) F hs, hd⟩

end RicciFlow.Analysis.Heat
