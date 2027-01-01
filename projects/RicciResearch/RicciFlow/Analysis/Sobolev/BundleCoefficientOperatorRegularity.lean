/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.BundleCoefficientContinuity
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
curve on each integer Sobolev space over an open time set. -/
theorem appHs_contDiffOn_of_joint
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (Φ : ℝ → SmoothCcTensor g r s) {S : Set ℝ} (hS : IsOpen S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun x : M => TensorRSSpace r s I x) p.1 ((Φ p.2).toSection p.1))
      (univ ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun a => appHs g r s n (Φ a)) S := by
  have hfin : ∀ k : ℕ, ∀ Ψ : ℝ → SmoothCcTensor g r s,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun x : M => TensorRSSpace r s I x) p.1 ((Ψ p.2).toSection p.1))
        (univ ×ˢ S) → ContDiffOn ℝ k (fun a => appHs g r s n (Ψ a)) S := by
    intro k
    induction k with
    | zero =>
      intro Ψ hΨ
      exact contDiffOn_zero.mpr (appHs_continuousOn_of_joint g r s n Ψ hΨ)
    | succ k ih =>
      intro Ψ hΨ
      obtain ⟨dΨ, hdΨ, _, hderiv⟩ := exists_timeDerivative_appHs g r s Ψ hS hΨ
      have hd (a : ℝ) (ha : a ∈ S) :
          HasDerivAt (fun z => appHs g r s n (Ψ z)) (appHs g r s n (dΨ a)) a := by
        apply RicciFlow.Analysis.Calculus.hasDerivAt_clm_of_apply_of_denseRange
          (e := id) denseRange_id
          ((appHs_continuousOn_of_joint g r s n dΨ hdΨ).continuousAt (hS.mem_nhds ha))
        filter_upwards [hS.mem_nhds ha] with z hz
        exact hderiv n z hz
      have hdc : ContDiffOn ℝ k (deriv (fun z => appHs g r s n (Ψ z))) S :=
        (ih dΨ hdΨ).congr (fun a ha => (hd a ha).deriv)
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiffOn_succ_iff_deriv_of_isOpen hS]
      refine ⟨fun a ha => (hd a ha).differentiableAt.differentiableWithinAt, ?_, hdc⟩
      intro hk
      norm_num at hk
  rw [contDiffOn_infty]
  exact fun k => hfin k Φ hjoint

end RicciFlow.Analysis.Sobolev
