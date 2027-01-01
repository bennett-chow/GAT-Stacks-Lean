/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Integrating an upper derivative bound down from a terminal trace -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- An upper derivative bound on the open slab and a terminal limit give a
lower bound at every earlier interior time. No terminal derivative or
integrability of the derivative is assumed. -/
theorem terminal_trace_lower_bound_of_deriv_le
    {F : ℝ → ℝ} {l h a c D : ℝ} (ha : a ∈ Ioo l h)
    (hd : ∀ t ∈ Ioo l h, DifferentiableAt ℝ F t)
    (hb : ∀ t ∈ Ioo l h, deriv F t ≤ D)
    (htrace : Tendsto F (𝓝[<] h) (𝓝 c)) : c-D*(h-a) ≤ F a := by
  have hMVT : ∀ᶠ t in 𝓝[<] h, F t-F a ≤ D*(t-a) := by
    filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht
    have hsub : Icc a t ⊆ Ioo l h := fun x hx =>
      ⟨ha.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
    have hc : ContinuousOn F (Icc a t) := fun x hx =>
      (hd x (hsub hx)).continuousAt.continuousWithinAt
    have hd' : DifferentiableOn ℝ F (interior (Icc a t)) := fun x hx =>
      (hd x (hsub (interior_subset hx))).differentiableWithinAt
    exact (convex_Icc a t).image_sub_le_mul_sub_of_deriv_le hc hd'
      (fun x hx => hb x (hsub (interior_subset hx))) a ⟨le_rfl,ht.1.le⟩
      t ⟨ht.1.le,le_rfl⟩ ht.1.le
  have hid : Tendsto (fun t : ℝ => t) (𝓝[<] h) (𝓝 h) := nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto (htrace.sub_const (F a))
    (tendsto_const_nhds.mul (hid.sub_const a)) hMVT
  linarith only [hlim]

/-- The normalization used for compact potential-cutoff pairings. -/
theorem terminal_trace_lower_bound_of_deriv_le_div
    {F : ℝ → ℝ} {l h a c C q R : ℝ} (ha : a ∈ Ioo l h)
    (hd : ∀ t ∈ Ioo l h, DifferentiableAt ℝ F t)
    (hb : ∀ t ∈ Ioo l h, deriv F t ≤ C / (q * R))
    (htrace : Tendsto F (𝓝[<] h) (𝓝 c)) : c-C / (q * R)*(h-a) ≤ F a :=
  terminal_trace_lower_bound_of_deriv_le ha hd hb htrace

end RicciFlow.VolumeDichotomy
