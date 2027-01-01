/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalCovariantHeatForcedEstimate
import RicciFlow.Analysis.Parabolic.TimeWeightedStrongPair
import RicciFlow.Analysis.Sobolev.CovariantHeatCore

/-! Local H¹ estimates for the actual connection heat equation with potential.
Time-weighting converts a uniform L² bound into a spatial derivative bound. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The geometric coefficients supply a positive interval and one constant
such that every all-order smooth Sobolev solution bounded by D in L² has
H¹ norm at most C D / r at positive times. -/
theorem exists_covariant_heat_local_H1_estimate
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b)) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : ℝ → SmoothCcTensor (g 0) 0 rank,
        (∀ n : ℕ, ContDiffOn ℝ ∞
          (fun r => ccTensorToHs (g 0) rank (n : ℝ) (A r)) (Icc 0 b)) →
        (∀ (n : ℕ) r, r ∈ Icc 0 b →
          HasDerivWithinAt (fun a => ccTensorToHs (g 0) rank (n : ℝ) (A a))
            (covariantHeatHs (g 0) (g r) rank n (V r)
              (ccTensorToHs (g 0) rank ((n + 2 : ℕ) : ℝ) (A r))) (Icc 0 b) r) →
        ∀ D : ℝ, (∀ r ∈ Icc 0 b, ‖A r‖ ≤ D) →
          ∀ r ∈ Ioc 0 T, ‖ccTensorToHs (g 0) rank 1 (A r)‖ ≤ (C / r) * D := by
  obtain ⟨T, hT, hTb, _, B, hB, hest⟩ := exists_local_covariant_heat_forced_estimates
    g rank V hb hg hV 0
  refine ⟨T, hT, hTb, B * Real.sqrt T, by positivity, fun A hs hd D hbound r hr => ?_⟩
  let f := fun a => ccTensorToHs (g 0) rank ((0 : ℕ) : ℝ) (A a)
  let z := fun a => ccTensorToHs (g 0) rank (((0 : ℕ) : ℝ) + 2) (A a)
  let J := tensorHsInclusion (g := g 0) (r := 0) (s := rank)
    (show ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2 by norm_num)
  let L := fun a => covariantPrincipalPartHs (g 0) (g a) rank 0 +
    (covariantHeatLowerOrderHs (g 0) (g a) rank 0 (V a)).comp
      (tensorHsInclusion (show ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2 by norm_num))
  have hsub : Icc 0 T ⊆ Icc 0 b := fun a ha => ⟨ha.1, ha.2.trans hTb⟩
  have hf : ContDiffOn ℝ 1 f (Icc 0 T) :=
    ((hs 0).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).mono hsub
  have hz : ContinuousOn z (Icc 0 T) := by
    let J2 := tensorHsInclusion (g := g 0) (r := 0) (s := rank)
      (show ((0 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ) by norm_num)
    have hc := J2.continuous.comp_continuousOn ((hs (0 + 2)).continuousOn.mono hsub)
    exact hc.congr (fun a _ => (tensorHsInclusion_ccTensorToHs _ _ _ _).symm)
  have hlink (a : ℝ) (_ha : a ∈ Icc 0 T) : J (z a) = f a :=
    tensorHsInclusion_ccTensorToHs _ _ _ _
  have hder (a : ℝ) (ha : a ∈ Ioo 0 T) : HasDerivAt f (L a (z a)) a := by
    have h := (hd 0 a (hsub ⟨ha.1.le, ha.2.le⟩)).hasDerivAt
      (Icc_mem_nhds ha.1 (ha.2.trans_le hTb))
    rw [covariantHeatHs_eq_principal_add_lower, tensorHsInclusion_ccTensorToHs,
      tensorHsInclusion_ccTensorToHs] at h
    simpa only [L, _root_.add_apply, ContinuousLinearMap.comp_apply, z,
      tensorHsInclusion_ccTensorToHs] using h
  have hfbound (a : ℝ) (ha : a ∈ Icc 0 T) :
      ‖f a‖ ≤ D := by
    dsimp only [f]
    rw [Nat.cast_zero, norm_ccTensorToHs_zero]
    exact hbound a (hsub ha)
  obtain ⟨u, U, F, hi, hu, _, _, hUF, hPDE, hF⟩ :=
    exists_time_weighted_strong_pair hT J L f z hf hz hlink hder hfbound
  have hpde : (timeH1.timeDeriv _ T u : ℝ → TensorHs (g 0) 0 rank ((0 : ℕ) : ℝ))
      =ᵐ[timeMeasure T] fun a => covariantPrincipalPartHs (g 0) (g a) rank 0 (U a) +
        covariantHeatLowerOrderHs (g 0) (g a) rank 0 (V a)
          (tensorHsInclusion (show ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2 by norm_num)
            (U a)) + F a := by
    simpa only [timeH1.timeDeriv_apply, L, _root_.add_apply, ContinuousLinearMap.comp_apply]
      using! hPDE
  obtain ⟨_, v, _, _, hv, hvbound⟩ := hest u U F hi hUF hpde
  have hvr : v r = r • ccTensorToHs (g 0) rank (((0 : ℕ) : ℝ) + 1) (A r) := by
    apply tensorHsInclusion_injective
      (show ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 1 by norm_num)
    rw [map_smul, tensorHsInclusion_ccTensorToHs, hv r ⟨hr.1.le, hr.2⟩,
      hu r ⟨hr.1.le, hr.2⟩]
  have hbnd := (hvbound r ⟨hr.1.le, hr.2⟩).trans (mul_le_mul_of_nonneg_left hF hB)
  rw [hvr, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1] at hbnd
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr.1).mpr
  calc
    _ = r * ‖ccTensorToHs (g 0) rank 1 (A r)‖ := by ring
    _ = r * ‖ccTensorToHs (g 0) rank (((0 : ℕ) : ℝ) + 1) (A r)‖ := by
      exact congrArg (fun a : ℝ => r * ‖ccTensorToHs (g 0) rank a (A r)‖)
        (by norm_num : (1 : ℝ) = ((0 : ℕ) : ℝ) + 1)
    _ ≤ B * (Real.sqrt T * (D)) := hbnd
    _ = _ := by ring

end RicciFlow.Analysis.Heat
