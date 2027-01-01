/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.BundleCoefficientClosedRegularity
import RicciFlow.Analysis.Calculus.StrongOperatorDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeDependentApplication

/-! All-order time regularity of multiplication by an actual smooth
bundle homomorphism, measured in Sobolev operator norm. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A jointly smooth bundle coefficient induces a smooth operator-norm
curve on each integer Sobolev space through both closed time endpoints. -/
theorem appHs_contDiffOn_Icc
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (Φ : ℝ → SmoothCcTensor g r s) {a b : ℝ} (hab : a < b)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun x : M => TensorRSSpace r s I x) p.1 ((Φ p.2).toSection p.1))
      (univ ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun a => appHs g r s n (Φ a)) (Icc a b) := by
  have hfin : ∀ k : ℕ, ∀ Ψ : ℝ → SmoothCcTensor g r s,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun x : M => TensorRSSpace r s I x) p.1 ((Ψ p.2).toSection p.1))
        (univ ×ˢ Icc a b) → ContDiffOn ℝ k (fun a => appHs g r s n (Ψ a)) (Icc a b) := by
    intro k
    induction k with
    | zero =>
      intro Ψ hΨ
      exact contDiffOn_zero.mpr (appHs_continuousOn_of_joint g r s n Ψ hΨ)
    | succ k ih =>
      intro Ψ hΨ
      obtain ⟨dΨ, hdΨ, hderiv⟩ := exists_appHsDeriv_Icc g r s Ψ hab hΨ
      have hD := appHs_continuousOn_of_joint g r s n dΨ hdΨ
      have hdi (z : ℝ) (hz : z ∈ Ioo a b) :
          HasDerivAt (fun u => appHs g r s n (Ψ u)) (appHs g r s n (dΨ z)) z := by
        apply RicciFlow.Analysis.Calculus.hasDerivAt_clm_of_apply_of_denseRange
          (e := id) denseRange_id (hD.continuousAt (Icc_mem_nhds hz.1 hz.2))
        filter_upwards [isOpen_Ioo.mem_nhds hz] with u hu
        intro U
        exact (hderiv n u (Ioo_subset_Icc_self hu) U).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
      have hd := RicciFlow.Analysis.Calculus.hasDerivWithinAt_Icc_of_continuous_derivative hab
        (appHs_continuousOn_of_joint g r s n Ψ hΨ) hD hdi
      have hdc : ContDiffOn ℝ k
          (derivWithin (fun z => appHs g r s n (Ψ z)) (Icc a b)) (Icc a b) :=
        (ih dΨ hdΨ).congr (fun z hz => (hd z hz).derivWithin (uniqueDiffOn_Icc hab z hz))
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      refine ⟨fun a ha => (hd a ha).differentiableWithinAt, ?_, hdc⟩
      intro hk
      norm_num at hk
  rw [contDiffOn_infty]
  exact fun k => hfin k Φ hjoint

end RicciFlow.Analysis.Sobolev
