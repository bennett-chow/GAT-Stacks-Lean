/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.BundleCoefficientTimeDerivative
import RicciFlow.Analysis.Sobolev.BundleCoefficientContinuity
import RicciFlow.Analysis.Calculus.StrongOperatorProduct
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeDependentApplication

/-! Smooth bundle coefficient application on closed time intervals.
The interior derivative is identified with the actual within derivative of
the coefficient, then extended continuously to the two endpoints. -/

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

/-- A smooth bundle coefficient on a closed interval has one smooth
derivative coefficient giving the actual derivative of its Sobolev
application to every fixed vector, including both endpoints. -/
theorem exists_appHsDeriv_Icc
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g r s) {a b : ℝ} (hab : a < b)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun x : M => TensorRSSpace r s I x) p.1 ((Φ p.2).toSection p.1))
      (univ ×ˢ Icc a b)) :
    ∃ dΦ : ℝ → SmoothCcTensor g r s,
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun x : M => TensorRSSpace r s I x) p.1 ((dΦ p.2).toSection p.1))
        (univ ×ˢ Icc a b) ∧
      ∀ (n : ℕ) t, t ∈ Icc a b → ∀ U : TensorHs g 0 r (n : ℝ),
        HasDerivWithinAt (fun z => appHs g r s n (Φ z) U)
          (appHs g r s n (dΦ t) U) (Icc a b) t := by
  obtain ⟨dΦ, hdjoint, hdmodel⟩ := exists_timeDerivCc_within g r s Φ
    (uniqueDiffOn_Icc hab) hjoint
  obtain ⟨dΨ, _, hΨmodel, hΨapp⟩ := exists_timeDerivative_appHs g r s Φ isOpen_Ioo
    (hjoint.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
  have heq (t : ℝ) (ht : t ∈ Ioo a b) : dΦ t = dΨ t := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    apply (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).injective
    apply ContinuousLinearMap.ext
    intro W
    apply ContinuousMultilinearMap.ext
    intro slots
    let Q : TensorRSModel r s ℝ E →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s => E) ℝ slots).comp
        (ContinuousLinearMap.apply ℝ (Tensor0SModel s ℝ E) W)
    have hD := Q.hasFDerivAt.comp_hasDerivAt t
      ((hdmodel t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hP := hΨmodel t ht x (Tensor0SSpace.ofModel (I := I) (x := x) W) slots
    simp only [toModel_tensorRS_apply, Tensor0SSpace.toModel_ofModel] at hP
    exact hD.unique hP
  refine ⟨dΦ, hdjoint, ?_⟩
  intro n t ht U
  apply RicciFlow.Analysis.Calculus.hasDerivWithinAt_Icc_of_continuous_derivative hab
    ((appHs_continuousOn_of_joint g r s n Φ hjoint).clm_apply continuousOn_const)
    ((appHs_continuousOn_of_joint g r s n dΦ hdjoint).clm_apply continuousOn_const) _ t ht
  intro z hz
  rw [heq z hz]
  exact hΨapp n z hz U

/-- Applying a jointly smooth bundle coefficient preserves every finite
time regularity order on the closed interval, including the endpoints. -/
theorem appHs_dyn_fin_Icc
    (g : SmoothRiemannianMetric I M) (r s n k : ℕ)
    (Φ : ℝ → SmoothCcTensor g r s) {a b : ℝ} (hab : a < b)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun x : M => TensorRSSpace r s I x) p.1 ((Φ p.2).toSection p.1))
      (univ ×ˢ Icc a b))
    (U : ℝ → TensorHs g 0 r (n : ℝ)) (hU : ContDiffOn ℝ k U (Icc a b)) :
    ContDiffOn ℝ k (fun t => appHs g r s n (Φ t) (U t)) (Icc a b) := by
  revert Φ U
  induction k with
  | zero =>
    intro Φ hjoint U hU
    exact contDiffOn_zero.mpr ((appHs_continuousOn_of_joint g r s n Φ hjoint).clm_apply
      (contDiffOn_zero.mp hU))
  | succ k ih =>
    intro Φ hjoint U hU
    obtain ⟨dΦ, hdjoint, hderiv⟩ := exists_appHsDeriv_Icc g r s Φ hab hjoint
    have hU' : ContDiffOn ℝ ((k : ℕ∞ω) + 1) U (Icc a b) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hU
    have hdata := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hU'
    have hd (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivWithinAt (fun z => appHs g r s n (Φ z) (U z))
          (appHs g r s n (dΦ t) (U t) +
            appHs g r s n (Φ t) (derivWithin U (Icc a b) t)) (Icc a b) t :=
      RicciFlow.Analysis.Calculus.hasDerivWithinAt_clm_apply_of_strong_derivative
        (appHs_continuousOn_of_joint g r s n Φ hjoint t ht)
        (hderiv n t ht (U t)) (hdata.1 t ht).hasDerivWithinAt
    have hdc : ContDiffOn ℝ k
        (derivWithin (fun z => appHs g r s n (Φ z) (U z)) (Icc a b)) (Icc a b) := by
      apply ((ih dΦ hdjoint U (hU.of_le (by exact_mod_cast Nat.le_succ k))).add
        (ih Φ hjoint (derivWithin U (Icc a b)) hdata.2.2)).congr
      intro t ht
      exact (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
    simp only [Nat.cast_add, Nat.cast_one]
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, ?_, hdc⟩
    intro hk
    norm_num at hk

end RicciFlow.Analysis.Sobolev
