/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedDistance

/-! # One common row offset for all terminal perturbations -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Bamler.MetricFlow
open scoped Topology
namespace BryantBlueprint
universe u

/-- Relative to the actual earlier expectation of the unperturbed terminal
pole, the projected first variation of every displaced pole is prescribed.
The subtracted physical expectation uses the same pole and the same earlier
observable for every displacement. -/
theorem tendsto_centered_kernel_observable_of_pinned_endpoints {I : Set ℝ} (F : MetricFlow.{u} I)
    {ι : Type*} {l : Filter ι} (s : ι → I) (t : I) (hst : ∀ i, s i < t)
    (u : ∀ i, F.Slice (s i) → ℝ) (hu : ∀ i, LipschitzWith 1 (u i))
    (hi : ∀ i x, Integrable (u i) (F.kernel (s i) t (hst i).le x))
    (a b p : F.Slice t) (hp : dist a p + dist p b = dist a b) (c ε r : ι → ℝ)
    (hr : ∀ i, 0 < r i)
    (ha : ∀ᶠ i in l, (∫ z, u i z ∂F.kernel (s i) t (hst i).le a) ≤ c i + ε i)
    (hb : ∀ᶠ i in l, c i + dist a b - ε i ≤ ∫ z, u i z ∂F.kernel (s i) t (hst i).le b)
    (hε : Tendsto (fun i => ε i / r i) l (𝓝 0)) :
    ∀ (y : ι → F.Slice t) (v : ℝ),
    Tendsto (fun i => (dist a (y i) - dist a p) / r i) l (𝓝 v) →
    Tendsto (fun i => (dist p b - dist (y i) b) / r i) l (𝓝 v) →
    Tendsto (fun i => ((∫ z, u i z ∂F.kernel (s i) t (hst i).le (y i)) -
      ∫ z, u i z ∂F.kernel (s i) t (hst i).le p) / r i) l (𝓝 v) := by
  have h₀ := tendsto_rescaled_pinned_heat F s t hst u hu hi a b p (fun _ => p) hp c ε r hr
    ha hb hε (v := 0) (by simpa only [sub_self, zero_div] using tendsto_const_nhds (x := (0 : ℝ)))
    (by simpa only [sub_self, zero_div] using tendsto_const_nhds (x := (0 : ℝ)))
  intro y v h₁ h₂
  have h := (tendsto_rescaled_pinned_heat F s t hst u hu hi a b p y hp c ε r hr
    ha hb hε h₁ h₂).sub h₀
  simpa only [sub_zero, ← sub_div, sub_sub_sub_cancel_right] using h

end BryantBlueprint
