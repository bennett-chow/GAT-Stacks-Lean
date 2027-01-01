/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Geometry.Manifold.BumpFunction

/-! # A global smooth family realizing a local vector-field flow

A manifold bump makes a prescribed smooth field complete without changing it
near the chosen base point. Its actual complete flow gives a globally smooth
family, satisfying the original differential equation on a genuine product
neighborhood of time zero and the chosen point. No uniformity over families of
input fields is asserted.
-/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- A globally smooth family agrees locally with the actual flow of the supplied
smooth field. Its initial-value identity holds everywhere. -/
theorem exists_global_smooth_local_flow
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M))) (p : M) :
    ∃ (Φ : ℝ × M → M) (U : Set M) (T : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ ∧
      (∀ x, Φ (0, x) = x) ∧ IsOpen U ∧ p ∈ U ∧ 0 < T ∧
      ∀ x ∈ U, ∀ t ∈ Set.Ioo (-T) T,
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ (s, x)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ (t, x)))) := by
  let χ : SmoothBumpFunction I p := Classical.choice inferInstance
  let W : (x : M) → TangentSpace I x := (χ : M → ℝ) • V
  have hW : ContMDiff I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) :=
    χ.contMDiff.smul_section hV
  have hsupp : IsCompact (tsupport W) := by
    change HasCompactSupport (fun x : M => χ x • (show E from V x))
    exact χ.hasCompactSupport.smul_right
  have hcomplete := exists_globalIntegralCurve_of_compactSupport W hW hsupp
  let Φ : ℝ × M → M := fun q => curveAt W hcomplete q.2 q.1
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ := contMDiff_curveAt W hW hcomplete
  have hzero (x : M) : Φ (0, x) = x := curveAt_zero W hcomplete x
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), p), W (Φ q) = V (Φ q) := by
    have hc : Tendsto Φ (𝓝 ((0 : ℝ), p)) (𝓝 p) := by
      simpa only [hzero] using (hΦ.continuous.continuousAt (x := (0, p))).tendsto
    filter_upwards [hc.eventually χ.eventuallyEq_one] with q hq
    change χ (Φ q) • V (Φ q) = V (Φ q)
    rw [hq, Pi.one_apply, one_smul]
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨T, hT, hTA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨U, hUB, hU, hp⟩ := mem_nhds_iff.mp hB
  refine ⟨Φ, U, T, hΦ, hzero, hU, hp, hT, ?_⟩
  intro x hx t ht
  have he : W (Φ (t, x)) = V (Φ (t, x)) := by
    apply hAB
    refine ⟨hTA ?_, hUB hx⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (abs_lt.mpr ht)
  have hd := curveAt_integralCurve W hcomplete x t
  rw [he] at hd
  exact hd

end DifferentialGeometry.Analysis.ODE
