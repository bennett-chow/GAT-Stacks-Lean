/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Order

/-! Compact convergence of continuous families on varying open domains. -/

open Set Filter Topology

namespace LocalFamilyConvergence

variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [UniformSpace Y]

/-- Joint continuity on an open domain gives uniform convergence on every compact
subset of a fixed parameter slice. No product domain is assumed. -/
theorem tendstoUniformlyOn_of_continuousOn {A : P → X → Y} {D : Set (P × X)}
    (hD : IsOpen D) (hA : ContinuousOn (fun q => A q.1 q.2) D)
    {p : P} {K : Set X} (hK : IsCompact K) (hKD : ∀ x ∈ K, (p, x) ∈ D) :
    TendstoUniformlyOn A (A p) (𝓝 p) K := by
  rw [tendstoUniformlyOn_iff_tendsto]
  apply Filter.tendsto_def.mpr
  intro U hU
  apply (Filter.prod_mono_right (𝓝 p) principal_le_nhdsSet)
  apply hK.mem_prod_nhdsSet_of_forall
  intro x hx
  have ha := (hA (p, x) (hKD x hx)).continuousAt (hD.mem_nhds (hKD x hx))
  have hb0 : ContinuousAt (A p) x :=
    ha.comp (continuous_const.prodMk continuous_id).continuousAt
  have hb : ContinuousAt (fun q : P × X => A p q.2) (p, x) :=
    hb0.comp continuous_snd.continuousAt
  have hc := (hb.prodMk ha).tendsto.mono_right (nhds_le_uniformity (A p x))
  rw [nhds_prod_eq] at hc
  exact hc.eventually hU

/-- Encoding an arbitrary filter by one new limit point does not require the
filter to be proper or countably generated. -/
theorem continuous_option_iff_tendsto {ι Z : Type*} [TopologicalSpace Z]
    (f : ι → Z) (z : Z) (l : Filter ι) :
    Continuous[nhdsAdjoint none (Filter.map some l), _]
        (fun q => q.elim z f) ↔ Tendsto f l (𝓝 z) := by
  rw [continuous_nhdsAdjoint_dom, Filter.tendsto_map'_iff]
  rfl


/-- Conversely, compact convergence on each open parameter slice detects joint
continuity when the spatial domain is locally compact. -/
theorem continuousOn_of_tendstoUniformlyOn [LocallyCompactSpace X]
    {A : P → X → Y} {D : Set (P × X)} (hD : IsOpen D)
    (hs : ∀ p, ContinuousOn (A p) ((fun x => (p, x)) ⁻¹' D))
    (h : ∀ p K, IsCompact K → (∀ x ∈ K, (p, x) ∈ D) →
      TendstoUniformlyOn A (A p) (𝓝 p) K) :
    ContinuousOn (fun q => A q.1 q.2) D := by
  intro q hq
  obtain ⟨K, hK, hqK, hKD⟩ := exists_compact_subset
    (hD.preimage (continuous_const.prodMk continuous_id)) hq
  have hslice : ContinuousAt (A q.1) q.2 :=
    (hs q.1 q.2 hq).continuousAt
      ((hD.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq)
  have ht := (tendstoUniformlyOn_iff_tendsto.mp
    (h q.1 K hK (fun x hx => hKD hx))).mono_left
      (Filter.prod_mono_right (𝓝 q.1)
        (le_principal_iff.mpr (mem_interior_iff_mem_nhds.mp hqK)))
  have hc : Tendsto (fun r : P × X => A q.1 r.2) (𝓝 q.1 ×ˢ 𝓝 q.2)
      (𝓝 (A q.1 q.2)) := hslice.tendsto.comp tendsto_snd
  have hj := hc.congr_uniformity ht
  rw [← nhds_prod_eq] at hj
  exact hj.mono_left nhdsWithin_le_nhds


omit [TopologicalSpace X] in
/-- Adding a limit point to the parameter filter preserves exactly uniform
convergence on any set; the set need not be compact or have interior. -/
theorem tendstoUniformlyOn_option_iff {ι : Type*}
    (A : Option ι → X → Y) (l : Filter ι) (K : Set X) :
    let := nhdsAdjoint none (Filter.map some l)
    TendstoUniformlyOn A (A none) (𝓝 none) K ↔
      TendstoUniformlyOn (fun p => A (some p)) (A none) l K := by
  let := nhdsAdjoint none (Filter.map some l)
  constructor
  · intro h U hU
    have he := h U hU
    rw [nhds_nhdsAdjoint_same] at he
    exact he.2
  · intro h U hU
    rw [nhds_nhdsAdjoint_same]
    refine ⟨?_, h U hU⟩
    change ∀ x ∈ K, (A none x, A none x) ∈ U
    intro x _
    exact refl_mem_uniformity hU

end LocalFamilyConvergence
