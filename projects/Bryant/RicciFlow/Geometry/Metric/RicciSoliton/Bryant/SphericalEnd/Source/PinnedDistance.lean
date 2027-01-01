/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lipschitz
import Mathlib.Analysis.Calculus.Monotone

/-! # Recovering a projected displacement from two regular endpoint heat averages -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
namespace BryantBlueprint
universe u

/-- Along a terminal geodesic, two accurate endpoint averages bound the full
heat expectation at any other point by its two terminal distances. -/
theorem heat_pinned_between_endpoints {I : Set ℝ} (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) (u : F.Slice s → ℝ) (hu : LipschitzWith 1 u)
    (hi : ∀ y, Integrable u (F.kernel s t hst.le y)) (a b p y : F.Slice t)
    (hp : dist a p + dist p b = dist a b) {c ε : ℝ}
    (ha : (∫ z, u z ∂F.kernel s t hst.le a) ≤ c + ε)
    (hb : c + dist a b - ε ≤ ∫ z, u z ∂F.kernel s t hst.le b) :
    let P := ∫ z, u z ∂F.kernel s t hst.le y
    dist p b - dist y b - ε ≤ P - (c + dist a p) ∧
      P - (c + dist a p) ≤ dist a y - dist a p + ε := by
  intro P
  have hLip := F.lipschitzWith_heat_of_pos s t hst zero_lt_one u hu hi
  have hya := hLip.dist_le_mul y a
  have hby := hLip.dist_le_mul b y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_comm y a] at hya
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_comm b y] at hby
  dsimp only [P]
  constructor <;> linarith only [(le_abs_self _).trans hya,(le_abs_self _).trans hby,ha,hb,hp]

/-- A common first variation of the two terminal distances at the chosen
spatial scale pins the first variation of the true heat expectation. -/
theorem tendsto_rescaled_pinned_heat {I : Set ℝ} (F : MetricFlow.{u} I)
    {ι : Type*} {l : Filter ι} (s : ι → I) (t : I) (hst : ∀ i, s i < t)
    (u : ∀ i, F.Slice (s i) → ℝ) (hu : ∀ i, LipschitzWith 1 (u i))
    (hi : ∀ i x, Integrable (u i) (F.kernel (s i) t (hst i).le x))
    (a b p : F.Slice t) (y : ι → F.Slice t) (hp : dist a p + dist p b = dist a b)
    (c ε r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ha : ∀ᶠ i in l, (∫ z, u i z ∂F.kernel (s i) t (hst i).le a) ≤ c i + ε i)
    (hb : ∀ᶠ i in l, c i + dist a b - ε i ≤ ∫ z, u i z ∂F.kernel (s i) t (hst i).le b)
    (hε : Tendsto (fun i => ε i / r i) l (𝓝 0)) {v : ℝ}
    (h₁ : Tendsto (fun i => (dist a (y i) - dist a p) / r i) l (𝓝 v))
    (h₂ : Tendsto (fun i => (dist p b - dist (y i) b) / r i) l (𝓝 v)) :
    Tendsto (fun i => ((∫ z, u i z ∂F.kernel (s i) t (hst i).le (y i)) -
      (c i + dist a p)) / r i) l (𝓝 v) := by
  have hh := ha.and hb |>.mono (fun i h => heat_pinned_between_endpoints F (s i) t (hst i)
    (u i) (hu i) (hi i) a b p (y i) hp h.1 h.2)
  have hhi := h₁.add hε
  have hlo := h₂.sub hε
  simp only [add_zero,sub_zero] at hhi hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hh] with i hx
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hx.1 (hr i).le
  · filter_upwards [hh] with i hx
    rw [← add_div]
    exact div_le_div_of_nonneg_right hx.2 (hr i).le

/-- A one-sided linear bound for a moving endpoint distance gives its ordinary
finite time derivative at almost every interior time. -/
theorem ae_differentiableAt_of_backward_linear_distortion (h : ℝ → ℝ)
    {a b C : ℝ} (hd : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → h s ≤ h t + C * (t - s)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ h t := by
  have hm : MonotoneOn (fun t => h t + C * t) (Ioo a b) := by
    intro s hs t ht hst
    linarith only [hd s hs t ht hst]
  filter_upwards [hm.ae_differentiableWithinAt measurableSet_Ioo,
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hh := ht.differentiableAt (isOpen_Ioo.mem_nhds hmem)
  have hlin : DifferentiableAt ℝ (fun z : ℝ => C * z) t := (differentiableAt_const (c := C)).mul
    (differentiableAt_id (x := t))
  simpa only [show ((fun z => h z + C * z) - (fun z => C * z)) = h from
    funext (fun z => add_sub_cancel_right (h z) (C * z))] using hh.sub hlin

end BryantBlueprint
