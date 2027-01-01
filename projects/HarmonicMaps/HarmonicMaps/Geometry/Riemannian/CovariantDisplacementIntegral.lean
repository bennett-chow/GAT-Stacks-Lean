/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. Parallel-frame calculations
adapt DifferentialGeometry at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
under Apache License 2.0. See LICENSES/DifferentialGeometry-NOTICE.txt.
-/
import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # Covariant displacement bounded by an integral

The integral retains the spatially varying curvature envelope. A full parallel
orthonormal frame gives the actual metric norm without a dimension factor.
-/
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The difference from parallel transport is bounded by the integral of any
integrable upper bound for the metric norm of the covariant derivative. -/
theorem norm_sub_parallel_le_integral_covDeriv_bound
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V P : ∀ t : ℝ, TangentSpace I (γ t)) {U : Set ℝ} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U)
    (hU : IsOpen U) (hab : a ≤ b) (hseg : Icc a b ⊆ U)
    (hVdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hPdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hPpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0)
    (hPa : P a = V a) {A : ℝ → ℝ} (hA : IntervalIntegrable A volume a b)
    (hbound : ∀ t ∈ Icc a b,
      Real.sqrt (g.inner (γ t) (covDerivAlong (I := I) g γ V t)
        (covDerivAlong (I := I) g γ V t)) ≤ A t) :
    Real.sqrt (g.inner (γ b) (V b - P b) (V b - P b)) ≤ ∫ t in a..b, A t := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
      have hv : V b = 0 := @Subsingleton.elim E hsub (V b) 0
      have hp : P b = 0 := @Subsingleton.elim E hsub (P b) 0
      simp only [hv, hp, sub_zero, map_zero, Real.sqrt_zero]
      exact intervalIntegral.integral_nonneg hab fun t ht =>
        (Real.sqrt_nonneg _).trans (hbound t ht)
  | inr hntr =>
      let : Nontrivial E := hntr
      let : NeZero (Module.finrank ℝ E) :=
        ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := E))⟩
      have hrank (z : M) : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E :=
        (tangentSpaceModelContinuousLinearEquiv (I := I) z).toLinearEquiv.finrank_eq
      let : NeZero (Module.finrank ℝ (TangentSpace I (γ a))) :=
        ⟨by rw [hrank]; exact NeZero.ne _⟩
      obtain ⟨basis, hbasis⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ a)
      obtain ⟨F, _, hFdiff, hFpar, hON⟩ :=
        exists_parallel_frame_on_Icc (I := I) g γ hγ hU hab hseg basis hbasis
      let y := perpCoeff (I := I) g F V
      let v := perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ V s)
      have hγat t (ht : t ∈ Icc a b) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
        ((hγ t (hseg ht)).contMDiffAt (hU.mem_nhds (hseg ht))).of_le (by norm_num)
      have hderiv t (ht : t ∈ Icc a b) : HasDerivAt y (v t) t := by
        let L : (Fin (Module.finrank ℝ (TangentSpace I (γ a))) → ℝ) ≃L[ℝ]
            EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (γ a)))) :=
          (EuclideanSpace.equiv _ ℝ).symm
        have hpi := hasDerivAt_pi.mpr fun i =>
          parInner_deriv (I := I) le_rfl g γ (F i) V t (hγat t ht)
            (hFdiff i t ht) (hVdiff t ht) (hFpar i t ht)
        exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
      have hnorm t (ht : t ∈ Icc a b)
          (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (γ a))))) :
          g.inner (γ t) (∑ i, z i • F i t) (∑ i, z i • F i t) = ‖z‖ ^ 2 := by
        rw [perpLift_inner (I := I) g F z z t (hON t ht), real_inner_self_eq_norm_sq]
      have hexp t (ht : t ∈ Icc a b) : (∑ i, y t i • F i t) = V t := by
        simpa only [y, perpCoeff_apply] using
          (gON_expand (I := I) g (γ t) (fun i => F i t) (hON t ht)
            (by simp only [Fintype.card_fin, hrank]) (V t)).symm
      have hPcoeff t (ht : t ∈ Icc a b) : perpCoeff (I := I) g F P t = y a := by
        ext i
        have hd s (hs : s ∈ Icc a b) :
            HasDerivAt (fun u => g.inner (γ u) (F i u) (P u)) 0 s := by
          simpa only [hPpar s hs, map_zero] using
            parInner_deriv (I := I) le_rfl g γ (F i) P s (hγat s hs)
              (hFdiff i s hs) (hPdiff s hs) (hFpar i s hs)
        have hc := constant_of_has_deriv_right_zero
          (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hd s (Set.mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht
        simpa only [y, perpCoeff_apply, hPa] using hc
      have hPexp : (∑ i, y a i • F i b) = P b := by
        rw [← hPcoeff b (right_mem_Icc.mpr hab)]
        simpa only [perpCoeff_apply] using
          (gON_expand (I := I) g (γ b) (fun i => F i b) (hON b (right_mem_Icc.mpr hab))
            (by simp only [Fintype.card_fin, hrank]) (P b)).symm
      have herror : (∑ i, (y b - y a) i • F i b) = V b - P b := by
        simp only [PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib,
          hexp b (right_mem_Icc.mpr hab), hPexp]
      have hvnorm t (ht : t ∈ Icc a b) : ‖v t‖ ≤ A t := by
        have hvexp : (∑ i, v t i • F i t) = covDerivAlong (I := I) g γ V t := by
          simpa only [v, perpCoeff_apply] using
            (gON_expand (I := I) g (γ t) (fun i => F i t) (hON t ht)
              (by simp only [Fintype.card_fin, hrank]) (covDerivAlong (I := I) g γ V t)).symm
        have h := hbound t ht
        rwa [← hvexp, hnorm t ht, Real.sqrt_sq (norm_nonneg _)] at h
      rw [← herror, hnorm b (right_mem_Icc.mpr hab), Real.sqrt_sq (norm_nonneg _)]
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hab
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      · exact Filter.Eventually.of_forall fun t ht => by
          rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
          exact hvnorm t (Ioo_subset_Icc_self ht)
      · exact hA

end DifferentialGeometry.Geometry.Riemannian.Variation
end
