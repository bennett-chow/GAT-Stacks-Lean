/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgePropagatorSobolev
import RicciFlow.Analysis.Heat.Evolving.HodgeReferenceL2Bound
import RicciFlow.Analysis.Heat.Evolving.LocalHodgeForcedEstimate
import RicciFlow.Analysis.Parabolic.TimeWeightedStrongPair

/-! The actual Hodge propagator gains one spatial Sobolev order from L²
initial data on a positive interval, with a bound uniform over smooth data. -/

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

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A local positive-time H¹ bound for the actual smooth-data Hodge
propagator, uniform over all initial one-forms. No heat kernel is assumed. -/
theorem exists_oneFormHeatEvolution_local_H1_bound
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : Tensor0SField (I := I) (M := M) ∞ 1, ∀ r ∈ Ioc 0 T,
        ‖ccTensorToHs (g 0) 1 1
          (compactCovariantTensor (g 0) (oneFormHeatEvolution g hb hg hflow η r))‖ ≤
        (C / r) * ‖compactCovariantTensor (g 0) η‖ := by
  obtain ⟨T, hT, hTb, _, B, hB, hest⟩ := exists_local_hodge_forced_estimates
    g hb hg hflow 0
  obtain ⟨D, hD, hbound⟩ := exists_oneFormHeatEvolution_reference_L2_bound g hb hg hflow (g 0)
  refine ⟨T, hT, hTb, B * Real.sqrt T * D, by positivity, fun η r hr => ?_⟩
  let A := fun a => compactCovariantTensor (g 0) (oneFormHeatEvolution g hb hg hflow η a)
  let f := fun a => ccTensorToHs (g 0) 1 ((0 : ℕ) : ℝ) (A a)
  let z := fun a => ccTensorToHs (g 0) 1 (((0 : ℕ) : ℝ) + 2) (A a)
  let J := tensorHsInclusion (g := g 0) (r := 0) (s := 1)
    (show ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 2 by norm_num)
  let L := fun a => covariantPrincipalPartHs (g 0) (g a) 1 0 +
    (hodgeOneFormLowerOrderHs (g 0) (g a) 0).comp
      (tensorHsInclusion (show ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2 by norm_num))
  obtain ⟨hs, hd⟩ := oneFormHeatEvolution_sobolev g hb hg hflow (g 0) η
  have hsub : Icc 0 T ⊆ Icc 0 b := fun a ha => ⟨ha.1, ha.2.trans hTb⟩
  have hf : ContDiffOn ℝ 1 f (Icc 0 T) :=
    ((hs 0).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).mono hsub
  have hz : ContinuousOn z (Icc 0 T) := by
    let J2 := tensorHsInclusion (g := g 0) (r := 0) (s := 1)
      (show ((0 : ℕ) : ℝ) + 2 ≤ ((0 + 2 : ℕ) : ℝ) by norm_num)
    have hc := J2.continuous.comp_continuousOn ((hs (0 + 2)).continuousOn.mono hsub)
    exact hc.congr (fun a _ => (tensorHsInclusion_ccTensorToHs _ _ _ _).symm)
  have hlink (a : ℝ) (_ha : a ∈ Icc 0 T) : J (z a) = f a :=
    tensorHsInclusion_ccTensorToHs _ _ _ _
  have hder (a : ℝ) (ha : a ∈ Ioo 0 T) : HasDerivAt f (L a (z a)) a := by
    have h := (hd 0 a (hsub ⟨ha.1.le, ha.2.le⟩)).hasDerivAt
      (Icc_mem_nhds ha.1 (ha.2.trans_le hTb))
    rw [hodgeOneFormHs_eq_principal_add_lower, tensorHsInclusion_ccTensorToHs,
      tensorHsInclusion_ccTensorToHs] at h
    simpa only [L, _root_.add_apply, ContinuousLinearMap.comp_apply, z,
      tensorHsInclusion_ccTensorToHs] using h
  have hfbound (a : ℝ) (ha : a ∈ Icc 0 T) :
      ‖f a‖ ≤ D * ‖compactCovariantTensor (g 0) η‖ := by
    dsimp only [f]
    rw [Nat.cast_zero, norm_ccTensorToHs_zero]
    exact hbound η a (hsub ha)
  obtain ⟨u, U, F, hi, hu, _, _, hUF, hPDE, hF⟩ :=
    exists_time_weighted_strong_pair hT J L f z hf hz hlink hder hfbound
  have hpde : (timeH1.timeDeriv _ T u : ℝ → TensorHs (g 0) 0 1 ((0 : ℕ) : ℝ))
      =ᵐ[timeMeasure T] fun a => covariantPrincipalPartHs (g 0) (g a) 1 0 (U a) +
        hodgeOneFormLowerOrderHs (g 0) (g a) 0
          (tensorHsInclusion (show ((0 : ℕ) : ℝ) + 1 ≤ ((0 : ℕ) : ℝ) + 2 by norm_num)
            (U a)) + F a := by
    simpa only [timeH1.timeDeriv_apply, L, _root_.add_apply, ContinuousLinearMap.comp_apply]
      using! hPDE
  obtain ⟨_, v, _, _, hv, hvbound⟩ := hest u U F hi hUF hpde
  have hvr : v r = r • ccTensorToHs (g 0) 1 (((0 : ℕ) : ℝ) + 1) (A r) := by
    apply tensorHsInclusion_injective
      (show ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) + 1 by norm_num)
    rw [map_smul, tensorHsInclusion_ccTensorToHs, hv r ⟨hr.1.le, hr.2⟩,
      hu r ⟨hr.1.le, hr.2⟩]
  have hbnd := (hvbound r ⟨hr.1.le, hr.2⟩).trans (mul_le_mul_of_nonneg_left hF hB)
  rw [hvr, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1] at hbnd
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr.1).mpr
  calc
    _ = r * ‖ccTensorToHs (g 0) 1 1 (A r)‖ := by ring
    _ = r * ‖ccTensorToHs (g 0) 1 (((0 : ℕ) : ℝ) + 1) (A r)‖ := by
      exact congrArg (fun a : ℝ => r * ‖ccTensorToHs (g 0) 1 a (A r)‖)
        (by norm_num : (1 : ℝ) = ((0 : ℕ) : ℝ) + 1)
    _ ≤ B * (Real.sqrt T * (D * ‖compactCovariantTensor (g 0) η‖)) := hbnd
    _ = _ := by ring

end RicciFlow.Analysis.Heat.Evolving
