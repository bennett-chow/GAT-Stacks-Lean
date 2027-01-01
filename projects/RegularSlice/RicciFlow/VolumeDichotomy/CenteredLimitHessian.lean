/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitBounds
import RicciFlow.VolumeDichotomy.LocalSignPullback

/-! # Vanishing of the actual centered Hessian on bounded patches -/
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy
variable {α : Type*} {l : Filter α}

/-- The Ricci coefficient in the centered Hessian tends to zero. -/
theorem centeredLimit_sqrt_scale_rate {Q f₀ : α → ℝ}
    (hQ : ∀ᶠ i in l, 0 < Q i) (hf : ∀ᶠ i in l, 0 < f₀ i)
    (hscale : Tendsto (fun i => Q i / f₀ i) l (𝓝 0)) :
    Tendsto (fun i => Q i / Real.sqrt (Q i * f₀ i)) l (𝓝 0) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hscale
  simp only [Real.sqrt_zero] at ht
  apply ht.congr'
  filter_upwards [hQ, hf] with i hqi hfi
  change Real.sqrt (Q i / f₀ i) = Q i / Real.sqrt (Q i * f₀ i)
  rw [Real.sqrt_mul hqi.le, Real.sqrt_div hqi.le]
  have hqn := (Real.sqrt_pos.2 hqi).ne'
  have hfn := (Real.sqrt_pos.2 hfi).ne'
  field_simp [hqn, hfn]
  nlinarith [Real.sq_sqrt hqi.le]

/-- Bounded metric and Ricci components imply vanishing Hessian components.
The geometric Hessian identity remains an explicit hypothesis here. -/
theorem centeredLimit_hessian_component_zero
    {Q f₀ θ A B H : α → ℝ} {m C D T : ℝ}
    (hm : 0 < m) (hQ : ∀ᶠ i in l, m ≤ Q i) (hf : Tendsto f₀ l atTop)
    (hscale : Tendsto (fun i => Q i / f₀ i) l (𝓝 0))
    (hθ : ∀ᶠ i in l, |θ i| ≤ T) (hA : ∀ᶠ i in l, |A i| ≤ C)
    (hB : ∀ᶠ i in l, |B i| ≤ D)
    (hid : ∀ᶠ i in l, H i = (A i / 2 - Q i * θ i * B i) /
      Real.sqrt (Q i * f₀ i)) : Tendsto H l (𝓝 0) := by
  have hqp : ∀ᶠ i in l, 0 < Q i := hQ.mono fun _ hi => hm.trans_le hi
  have hfp : ∀ᶠ i in l, 0 < f₀ i := hf.eventually (eventually_gt_atTop 0)
  have hinv := (centeredLimit_denominator_rates hm hQ hf).2
  have hfirst := (centeredLimit_bounded_mul_zero hA hinv).div_const 2
  have hprod : ∀ᶠ i in l, |θ i * B i| ≤ T * D := by
    filter_upwards [hθ, hB] with i hti hbi
    rw [abs_mul]
    exact mul_le_mul hti hbi (abs_nonneg _) ((abs_nonneg _).trans hti)
  have hsecond := centeredLimit_bounded_mul_zero hprod
    (centeredLimit_sqrt_scale_rate hqp hfp hscale)
  have hout := hfirst.sub hsecond
  simp only [sub_zero, zero_div] at hout
  apply hout.congr'
  filter_upwards [hid] with i hi
  rw [hi]
  ring

section Canonical
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- The true pulled-back centered Hessian tends to zero on every bounded patch
where metric and Ricci components are bounded. The chart may be incomplete. -/
theorem centeredLimit_pullback_hessian_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (Q f₀ s : α → ℝ) {m L C D : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hQ : ∀ i, m ≤ Q i) (hs : ∀ i, |s i| ≤ L) (hs' : ∀ i, s i ≤ m / 2)
    (φ : α → N → M) (hφ : ∀ i, IsLocalDiffeomorph J I ∞ (φ i))
    (y : N) (v w : TangentSpace J y)
    (hf : Tendsto f₀ l atTop) (hscale : Tendsto (fun i => Q i / f₀ i) l (𝓝 0))
    (hA : ∀ᶠ i in l,
      |(localPullMetric (localSignScaledMetric hn (Q i) (hm.trans_le (hQ i)) (s i))
        (φ i) (hφ i)).inner y v w| ≤ C)
    (hB : ∀ᶠ i in l,
      |ricciTensor
        (localPullMetric (localSignScaledMetric hn (Q i) (hm.trans_le (hQ i)) (s i))
          (φ i) (hφ i)) y v w| ≤ D) :
    Tendsto (fun i => hessFun
      (localPullMetric (localSignScaledMetric hn (Q i) (hm.trans_le (hQ i)) (s i))
        (φ i) (hφ i))
      (localPullPotential (localSignCenteredPotential hn (Q i) (f₀ i) (s i))
        (φ i) (hφ i)) y v w) l (𝓝 0) := by
  refine centeredLimit_hessian_component_zero hm (Eventually.of_forall hQ) hf hscale
    (θ := fun i => 1 - s i / Q i) (T := 1 + L / m) ?_ hA hB ?_
  · exact Eventually.of_forall fun i => by
      obtain ⟨hlo, hhi⟩ := localSign_shift_factor_bounds hm hL (hQ i) (hs i) (hs' i)
      rw [abs_of_nonneg (by linarith)]
      exact hhi
  · exact Eventually.of_forall fun i => by
      rw [localSign_pullback_centered_hessian hn (hm.trans_le (hQ i))
        (by have := hs' i; have := hQ i; linarith)]
      congr 2
      field_simp [(hm.trans_le (hQ i)).ne']

end Canonical
end RicciFlow.VolumeDichotomy
