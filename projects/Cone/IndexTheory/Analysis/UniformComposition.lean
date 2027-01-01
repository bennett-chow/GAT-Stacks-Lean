import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform composition near a compact limiting range -/
open Set Filter
open scoped Topology Uniformity

/-- Continuity at a compact limiting range suffices to preserve uniform
convergence. The approximating values need not lie in that compact set. -/
theorem IsCompact.comp_tendstoUniformlyOn_of_continuousAt
    {ι α β γ : Type*} [UniformSpace β] [UniformSpace γ]
    {p : Filter ι} {s : Set α} {t : Set β} {F : ι → α → β} {f : α → β}
    {g : β → γ} (ht : IsCompact t) (hg : ∀ y ∈ t, ContinuousAt g y)
    (hF : TendstoUniformlyOn F f p s) (hf : MapsTo f s t) :
    TendstoUniformlyOn (fun n x => g (F n x)) (fun x => g (f x)) p s := by
  intro r hr
  have h := hF _ (ht.uniformContinuousAt_of_continuousAt g hg hr)
  filter_upwards [h] with n hn
  intro x hx
  exact hn x hx (hf hx)
