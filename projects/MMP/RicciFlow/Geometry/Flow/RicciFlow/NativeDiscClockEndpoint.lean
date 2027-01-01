/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockAtlas

/-! # Pointwise terminal trace and vanishing lag times speed -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The future tangent bound and an upper speed bound suffice.
There is no uniform limit in the spatial variable here. -/
def nativeDiscClockEndpointContract : Prop :=
  ∀ (f v : ℝ → ℝ) (s T B d : ℝ), 0 < s → s < T → 0 ≤ B →
    (∀ t ∈ Ioo s T, HasDerivAt f (v t) t) →
    (∀ t ∈ Ioo s T, -B ≤ f t ∧ v t ≤ B) →
    (∀ t ∈ Ioo s T, ∀ b ∈ Ioo s T,
      0 ≤ (b - t) * v t + f t - f b + d * (b * Real.log (b / t) - (b - t))) →
    ∃ l : ℝ, Tendsto f (𝓝[<] T) (𝓝 l) ∧
      Tendsto (fun t => (T - t) * v t) (𝓝[<] T) (𝓝 0) ∧
      ∀ t ∈ Ioo s T,
        0 ≤ (T - t) * v t + f t - l + d * (T * Real.log (T / t) - (T - t))

private lemma clock_point_limit (f v : ℝ → ℝ) (s T B : ℝ) (hs : s < T) (hB : 0 ≤ B)
    (hd : ∀ t ∈ Ioo s T, HasDerivAt f (v t) t)
    (hb : ∀ t ∈ Ioo s T, -B ≤ f t ∧ v t ≤ B) :
    ∃ l : ℝ, Tendsto f (𝓝[<] T) (𝓝 l) := by
  let g := fun t => f t - B * t
  have hg (t) (ht : t ∈ Ioo s T) : HasDerivAt g (v t - B) t := by
    have h := (hd t ht).sub ((hasDerivAt_id' t).const_mul B)
    rw [mul_one] at h
    exact h
  have ha : AntitoneOn g (Ioo s T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => v t - B)
      (convex_Ioo s T) (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr (hb t (interior_subset ht)).2)
  have hlow : BddBelow (g '' Ioo s T) := by
    refine ⟨-B - B * T, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact sub_le_sub (hb t ht).1 (mul_le_mul_of_nonneg_left ht.2.le hB)
  have h := ha.tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.mpr hs) hlow
  have hi : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨sInf (g '' Ioo s T) + B * T, ?_⟩
  simpa only [g, sub_add_cancel] using h.add (hi.const_mul B)

/-- Pass the future tangent inequality to the endpoint for
each fixed earlier clock. Only then move the earlier clock. -/
theorem native_disc_clock_endpoint : nativeDiscClockEndpointContract := by
  intro f v s T B d hs hT hB hd hb htan
  obtain ⟨l, hl⟩ := clock_point_limit f v s T B hT hB hd hb
  have h : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := hs.trans hT
  have he (t) (h₁ : t ∈ Ioo s T) :
      0 ≤ (T - t) * v t + f t - l + d * (T * Real.log (T / t) - (T - t)) := by
    have hp := hs.trans h₁.1
    have hr := (h.div_const t).log (div_pos ht hp).ne'
    apply ge_of_tendsto ((((h.sub_const t).mul_const (v t)).add_const (f t) |>.sub hl).add
      (((h.mul hr).sub (h.sub_const t)).const_mul d))
    filter_upwards [Ioo_mem_nhdsLT hT] with b h₂ using htan t h₁ b h₂
  refine ⟨l, hl, ?_, he⟩
  have hr := ((tendsto_const_nhds (x := T)).div h ht.ne').log (div_pos ht ht).ne'
  have hu : Tendsto (fun t => (T - t) * B) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using (h.const_sub T).mul_const B
  have hlow : Tendsto (fun t => l - f t - d * (T * Real.log (T / t) - (T - t)))
      (𝓝[<] T) (𝓝 0) := by
    simpa only [div_self ht.ne', Real.log_one, mul_zero, sub_self, Pi.div_apply] using
      (hl.const_sub l).sub (((hr.const_mul T).sub (h.const_sub T)).const_mul d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu
  · filter_upwards [Ioo_mem_nhdsLT hT] with t h₁
    linarith only [he t h₁]
  filter_upwards [Ioo_mem_nhdsLT hT] with t h₁
  exact mul_le_mul_of_nonneg_left (hb t h₁).2 (sub_nonneg.mpr h₁.2.le)

end DifferentialGeometry.PDE.RicciFlow
end
