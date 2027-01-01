/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SobolevDifferentiableHodgeEvolution
import RicciFlow.Analysis.Sobolev.HodgeAppliedRegularity

/-! All orders of time differentiability of the actual Hodge evolution in
fixed Sobolev spaces, on the interior time interval. Closed-endpoint
continuity and first derivatives are retained in the existence statement. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A compatible all-order Sobolev evolution satisfying the pointwise
Hodge equation is smooth in time on its open time domain. -/
theorem hodge_sobolev_time_contDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ} (hS : IsOpen S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r)
    (q : SmoothRiemannianMetric I M)
    (U : ∀ n : ℕ, ℝ → TensorHs q 0 1 (n : ℝ))
    (hc : ∀ n, ContinuousOn (U n) S)
    (hd : ∀ (n : ℕ) t, t ∈ S → HasDerivWithinAt (U n)
      (hodgeOneFormHs q (g t) n (U (n + 2) t)) S t) :
    ∀ n, ContDiffOn ℝ ∞ (U n) S := by
  have hfin : ∀ k : ℕ, ∀ n, ContDiffOn ℝ k (U n) S := by
    intro k
    induction k with
    | zero => exact fun n => contDiffOn_zero.mpr (hc n)
    | succ k ih =>
      intro n
      have hder : ContDiffOn ℝ k (deriv (U n)) S := by
        apply (hodgeOneFormHs_apply_contDiffOn_of_flow q g hS hg hflow n k
          (U (n + 2)) (ih (n + 2))).congr
        intro t ht
        exact ((hd n t ht).hasDerivAt (hS.mem_nhds ht)).deriv
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiffOn_succ_iff_deriv_of_isOpen hS]
      refine ⟨fun t ht => (hd n t ht).differentiableWithinAt, ?_, hder⟩
      intro hk
      norm_num at hk
  intro n
  rw [contDiffOn_infty]
  exact fun k => hfin k n

/-- Smooth initial data yield actual smooth spatial covectors evolving
smoothly in time in every Sobolev norm on the interior. The original closed
interval, initial datum, endpoint continuity and within derivatives remain
part of the conclusion. -/
theorem exists_time_smooth_sobolev_hodge_evolution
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
      (∀ n : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Ioo 0 b)) ∧
      ∀ (n : ℕ) t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun r => ccTensorToHs q 1 (n : ℝ) (F r))
          (hodgeOneFormHs q (g t) n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F t))) (Icc 0 b) t := by
  obtain ⟨F, hF0, hc, hd⟩ := exists_sobolev_differentiable_hodge_evolution g hb hg hflow q η
  refine ⟨F, hF0, hc, ?_, hd⟩
  apply hodge_sobolev_time_contDiffOn g isOpen_Ioo
    (hg.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
    (fun r hr x v w => (hflow r (Ioo_subset_Icc_self hr) x v w).mono Ioo_subset_Icc_self)
    q (fun n t => ccTensorToHs q 1 (n : ℝ) (F t))
    (fun n => (hc n).mono Ioo_subset_Icc_self)
  intro n t ht
  exact (hd n t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self

end RicciFlow.Analysis.Heat
