/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.WeightedLevelContinuity
import RicciFlow.Analysis.Manifold.ScalarSard
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Continuity of reciprocal-gradient area at positive regular values -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- A positive regular value has a compact continuous scalar cutoff which is one
near that value and whose pullback is supported on actual regular points. -/
theorem exists_regular_value_weight {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ W : M → ℝ, Continuous W ∧ HasCompactSupport W ∧
      (∀ x ∈ tsupport W, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      ∀ᶠ t in 𝓝 s, ∀ x, f x = t → W x = 1 := by
  let B := f '' {x | x ∈ tsupport f ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0}
  have hBc : IsCompact B := (compact_null_critical_values hf hc).1
  have hsB : s ∉ B := by
    rintro ⟨x, hx, hxs⟩
    exact hreg x hxs hx.2
  have hN : Ioi (0 : ℝ) ∩ Bᶜ ∈ 𝓝 s :=
    inter_mem (Ioi_mem_nhds hs) (hBc.isClosed.isOpen_compl.mem_nhds hsB)
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  let ρ : ContDiffBump s := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  let W : M → ℝ := fun x => ρ (f x)
  have hW : Continuous W := ρ.continuous.comp hf.continuous
  have hρ0 : ρ 0 = 0 := by
    by_contra h
    have hm : (0 : ℝ) ∈ Metric.closedBall s d := by
      have := subset_tsupport ρ h
      simpa only [ρ.tsupport_eq] using this
    exact (lt_irrefl (0 : ℝ)) (hsub hm).1
  have hWK : HasCompactSupport W := by
    apply hc.of_isClosed_subset (isClosed_tsupport W)
    apply closure_minimal
    · intro x hx
      apply subset_tsupport f
      intro hfx
      exact hx (by simp only [W, hfx, hρ0])
    · exact isClosed_tsupport f
  have hsupport : tsupport W ⊆ f ⁻¹' Metric.closedBall s d := by
    apply closure_minimal
    · intro x hx
      have := subset_tsupport ρ hx
      simpa only [ρ.tsupport_eq, mem_preimage] using this
    · exact Metric.isClosed_closedBall.preimage hf.continuous
  refine ⟨W, hW, hWK, ?_, ?_⟩
  · intro x hx hcrit
    have hxN := hsub (hsupport hx)
    apply hxN.2
    exact ⟨x, ⟨subset_tsupport f (ne_of_gt hxN.1), hcrit⟩, rfl⟩
  · filter_upwards [ρ.eventuallyEq_one] with t ht x hfx
    simpa only [W, hfx, Pi.one_apply] using ht

/-- The actual reciprocal-gradient level area is continuous at every positive
regular value of a compactly supported smooth scalar function. -/
theorem continuousAt_level_inverseGradient
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ContinuousAt (fun t : ℝ => ∫ x in {x | f x = t},
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
        ∂riemannianHausdorffMeasure g n) s := by
  obtain ⟨W, hW, hK, hr, heq⟩ := exists_regular_value_weight hf hc hs hreg
  obtain ⟨_, h⟩ := continuous_integrable_level_inverseGradient g hf hW hK hr
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [heq] with t ht
  apply setIntegral_congr_fun (isClosed_eq hf.continuous continuous_const).measurableSet
  intro x hx
  dsimp only
  rw [ht x hx, one_div]

/-- The same actual level integrand is integrable at each positive regular value. -/
theorem integrableOn_level_inverseGradient
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    IntegrableOn (fun x =>
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹)
      {x | f x = s} (riemannianHausdorffMeasure g n) := by
  obtain ⟨W, hW, hK, hr, heq⟩ := exists_regular_value_weight hf hc hs hreg
  have h := (continuous_integrable_level_inverseGradient g hf hW hK hr).1 s
  apply h.congr
  filter_upwards [ae_restrict_mem
    (isClosed_eq hf.continuous continuous_const).measurableSet] with x hx
  rw [heq.self_of_nhds x hx, one_div]

end RicciFlow.Analysis.Manifold.Coarea
