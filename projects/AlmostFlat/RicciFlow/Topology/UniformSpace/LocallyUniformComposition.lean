/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Continuous postcomposition of a locally uniform limit -/

open Filter Set
open scoped Topology Uniformity

/-- A continuous map preserves locally uniform convergence to a continuous
limit. Uniform continuity of the postcomposition on its whole domain is not
needed. -/
theorem TendstoLocallyUniformlyOn.continuous_comp
    {X Y Z ι : Type*} [TopologicalSpace X] [UniformSpace Y] [UniformSpace Z]
    {F : ι → X → Y} {f : X → Y} {l : Filter ι} {s : Set X}
    (hF : TendstoLocallyUniformlyOn F f l s) (hf : ContinuousOn f s)
    {g : Y → Z} (hg : Continuous g) :
    TendstoLocallyUniformlyOn (fun n x => g (F n x)) (fun x => g (f x)) l s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hF ⊢
  intro x hx
  have hlim : Tendsto (fun y : ι × X => f y.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  have happ : Tendsto (fun y : ι × X => F y.1 y.2) (l ×ˢ 𝓝[s] x) (𝓝 (f x)) :=
    hlim.congr_uniformity (hF x hx)
  exact ((hg.continuousAt.tendsto.comp hlim).prodMk_nhds
    (hg.continuousAt.tendsto.comp happ)).mono_right (nhds_le_uniformity (g (f x)))
