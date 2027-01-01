/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Soliton.Stationary
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.CanonicalIdentification

/-! # A Ricci-flat shrinking slice is stationary through terminal time -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow.Soliton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A Ricci-flat shrinking slice of the actual bounded terminal Ricci flow
makes the whole remaining closed metric slab stationary. Terminal equality
uses continuity, without evaluating the canonical metric at zero scale. -/
theorem metric_eq_shrinker_slice_of_ricciTensor_zero {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {τ ρ R : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ)
    (hcarrier : Icc (T - ρ) T ⊆ D.carrier) (hregular : Ioo (T - ρ) T ⊆ D.regular)
    (hcurv : ∀ t ∈ Icc (T - ρ) T, ∀ x,
      normSq0S (S.base.metric t) x 4 (metricRm04At (S.base.metric t) x) ≤ R)
    (hcomplete : RiemannianMetricComplete (S.base.metric T))
    (f : C^∞⟮I, M; ℝ⟯) (hsol : gradientRicciSoliton (S.base.metric (T - τ)) f τ⁻¹)
    (hric : ∀ x : M, ∀ v w : TangentSpace I x,
      ricciTensor (S.base.metric (T - τ)) x v w = 0) :
    ∀ t ∈ Icc (T - τ) T, S.base.metric t = S.base.metric (T - τ) := by
  have hslice : T - τ ∈ Icc (T - ρ) T := ⟨by linarith, by linarith⟩
  have hterminal : T ∈ Icc (T - ρ) T := ⟨by linarith, le_rfl⟩
  have hcompleteSlice := complete_of_curvature_bound S hS hcarrier hregular hcurv
    hslice hterminal hcomplete
  have hi : ∀ t ∈ Ico (T - τ) T, S.base.metric t = S.base.metric (T - τ) := by
    intro t ht
    have hscale : 0 < 1 - τ⁻¹ * (t - (T - τ)) := by
      apply (mul_pos_iff_of_pos_left hτ).mp
      have heq : τ * (1 - τ⁻¹ * (t - (T - τ))) = T - t := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
        ring
      rw [heq]
      exact sub_pos.mpr ht.2
    rw [metric_eq_canonicalMetricFamily_of_gradientRicciSoliton S hS
      (by linarith : T - ρ < T - τ) hcarrier hregular hcurv hcompleteSlice f hsol
      ⟨ht.1, ht.2.le⟩ hscale]
    exact canonicalMetricFamily_eq_of_ricciTensor_zero _ f _ hcompleteSlice hsol hric _
  intro t ht
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hc : ContinuousOn (fun q => (S.base.metric q).inner x v w) (Icc (T - τ) T) :=
    (hS.smoothMetric.coeff_cont x v w).mono
      (fun q hq => hcarrier ⟨by linarith [hq.1], hq.2⟩)
  have heq : EqOn (fun q => (S.base.metric q).inner x v w)
      (fun _ => (S.base.metric (T - τ)).inner x v w) (Ico (T - τ) T) := by
    intro q hq
    change (S.base.metric q).inner x v w = (S.base.metric (T - τ)).inner x v w
    rw [hi q hq]
  exact heq.of_subset_closure hc continuousOn_const Ico_subset_Icc_self
    (by rw [closure_Ico (by linarith : T - τ ≠ T)]) ht

end RicciFlow.Geometry.Flow.Soliton
