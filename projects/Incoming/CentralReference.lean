/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CentralReferenceInputs
import HorizontalTensor

/-! # From the comparison on the resolution to both original metric carriers -/

noncomputable section

open Set Filter Manifold Bundle ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold NNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {B : Type*} [TopologicalSpace B] [ChartedSpace K B] [IsManifold J ∞ B]

local notation "I" => 𝓘(ℝ, E)

open private dense_pullback from HorizontalTensor

/-- A single comparison on U controls the full tangent bundle and distances
on V, and gives a positive metric on each smaller label space. -/
theorem central_reference [ConnectedSpace V] (j : U → V) (f : U → B) (p : V → B)
    (Q : ℝ → SmoothRiemannianMetric I U) (g : ℝ → SmoothRiemannianMetric I V)
    (h : SmoothRiemannianMetric J B) : CentralReference j f p Q g h := by
  intro dense hj hp eq inj T a κ n hT ha hn tr low
  subst f
  have h₁ := hp.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have chain (x : U) : mfderiv I J (p ∘ j) x =
      (mfderiv I J p (j x)).comp (mfderiv I I j x) :=
    mfderiv_comp x (hp.mdifferentiableAt (by decide)) (hj.mdifferentiableAt (by decide))
  have onto (x : U) : Function.Surjective (mfderiv I I j x) := by
    apply (LinearMap.injective_iff_surjective (f := ((mfderiv I I j x).toLinearMap :
      E →ₗ[ℝ] E))).mp
    intro u v he
    apply inj x
    rw [chain]
    exact congrArg (mfderiv I J p (j x)) he
  have immersion (x : U) : Function.Injective (mfderiv I J p (j x)) := by
    intro u v
    obtain ⟨r, rfl⟩ := onto x u
    obtain ⟨s, rfl⟩ := onto x v
    intro he
    exact congrArg (mfderiv I I j x) (inj x (by rw [chain]; exact he))
  let c := a / n / 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := half_pos (div_pos ha hn')
  let C : ℝ≥0 := ⟨Real.sqrt c⁻¹, Real.sqrt_nonneg _⟩
  have sq : (C : ℝ) ^ 2 = c⁻¹ := Real.sq_sqrt (inv_pos.mpr hc).le
  have hC : 0 < C := NNReal.coe_pos.mp (Real.sqrt_pos.mpr (inv_pos.mpr hc))
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * κ * t < c := by
    have lim : Tendsto (fun t : ℝ => 2 * κ * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * κ)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0 : ℝ))))
    exact lim.eventually (gt_mem_nhds hc)
  have bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x v,
      h.inner (p x) (mfderiv I J p x v) (mfderiv I J p x v) ≤
        (C : ℝ) ^ 2 * (g t).inner x v v := by
    filter_upwards [small, Ioc_mem_nhdsGT hT] with t near ht
    have le : c ≤ a / n - 2 * κ * t := by unfold c at *; linarith
    apply dense_pullback dense (g t) h p h₁
    intro x v
    obtain ⟨w, rfl⟩ := onto x v
    have step := low t ht (sub_pos.mp (hc.trans_le le)) x w
    rw [chain, tr t ht] at step
    rw [sq, le_inv_mul_iff₀ hc]
    exact (mul_le_mul_of_nonneg_right le (metric_inner_self_nonneg _ _ _)).trans step
  refine ⟨C, hC, bound, ?_, ?_⟩
  · filter_upwards [bound] with t ht
    intro x y
    have le := riemannianEDistOf_map_le_of_quad_bound (g t) h p C hC h₁ ht x y
    have ne := ENNReal.mul_ne_top (a := (C : ENNReal)) ENNReal.coe_ne_top
      (riemannianEDistOf_ne_top (g t) x y)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using ENNReal.toReal_mono ne le
  · intro D _ _ _ _ l r hl sub iso
    have diff (x : D) : mfderiv I J (p ∘ l) x =
        (mfderiv I J p (l x)).comp (mfderiv I I l x) :=
      mfderiv_comp x (hp.mdifferentiableAt (by decide)) (hl.mdifferentiableAt (by decide))
    have li (x : D) : Function.Injective (mfderiv I J (p ∘ l) x) := by
      obtain ⟨y, hy⟩ := sub (mem_range_self x)
      have hi : Function.Injective (mfderiv I J p (l x)) := hy ▸ immersion y
      intro u v e
      rw [diff] at e
      have e' : mfderiv I I l x u = mfderiv I I l x v := hi e
      by_contra hne
      have pos := (r T).pos x (u - v) (sub_ne_zero.mpr hne)
      rw [iso T, map_sub, e', sub_self, _root_.map_zero] at pos
      exact lt_irrefl _ pos
    refine ⟨h.pullbackOfImmersion (p ∘ l) (hp.comp hl) li, c, hc, ?_⟩
    filter_upwards [bound] with t ht
    intro x v
    rw [SmoothRiemannianMetric.pullbackOfImmersion_inner, diff, iso t]
    specialize ht (l x) (mfderiv I I l x v)
    rwa [sq, le_inv_mul_iff₀ hc] at ht

end MMPCheck.Projective
end
