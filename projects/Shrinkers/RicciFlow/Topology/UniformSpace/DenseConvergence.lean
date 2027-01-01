/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.ContinuousMap.Basic
/-! # Continuous extension of dense limits of equicontinuous families
A compact Hausdorff uniform target supplies a product-topology cluster point.
Equicontinuity and the prescribed dense values identify one continuous extension,
and the same original filter converges uniformly on each compact subset.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace Equicontinuous
/-- Dense-set convergence of an equicontinuous family into a compact Hausdorff uniform
space constructs a unique continuous limit, with convergence uniform on compact subsets. -/
theorem exists_unique_continuous_limit_of_dense
    {ι X Y : Type*} [TopologicalSpace X] [UniformSpace Y] [CompactSpace Y] [T2Space Y]
    {l : Filter ι} [l.NeBot] {F : ι → X → Y} (hF : Equicontinuous F)
    {s : Set X} (hs : Dense s) (r : X → Y)
    (hr : ∀ x ∈ s, Tendsto (fun i => F i x) l (𝓝 (r x))) :
    ∃! g : C(X, Y), EqOn g r s ∧
      (∀ x, Tendsto (fun i => F i x) l (𝓝 (g x))) ∧
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn F g l K := by
  obtain ⟨g, hg⟩ := exists_clusterPt_of_compactSpace (map F l)
  have hgr : g ∈ closure (range F) :=
    hg.mem_closure_of_mem (range F) (mem_map.mpr (Eventually.of_forall fun i => mem_range_self i))
  have hgc : Continuous g :=
    (Set.Equicontinuous.closure (equicontinuous_iff_range.mp hF)).continuous_of_mem hgr
  have heq : EqOn g r s := by
    intro x hx
    let : NeBot (𝓝 g ⊓ map F l) := hg
    have hgx : Tendsto (fun f : X → Y => f x) (𝓝 g ⊓ map F l) (𝓝 (g x)) :=
      (continuous_apply x).continuousAt.mono_left inf_le_left
    have hrx : Tendsto (fun f : X → Y => f x) (map F l) (𝓝 (r x)) := by
      change map (fun f : X → Y => f x) (map F l) ≤ 𝓝 (r x)
      simpa only [Filter.Tendsto, map_map, Function.comp_def] using hr x hx
    exact tendsto_nhds_unique hgx (hrx.mono_left inf_le_right)
  have hall (x : X) : Tendsto (fun i => F i x) l (𝓝 (g x)) := by
    apply (hF x).tendsto_of_mem_closure (hgc.continuousAt.mono_left inf_le_left) _ (hs x)
    intro y hy
    rw [heq hy]
    exact hr y hy
  have hcompact (K : Set X) (hK : IsCompact K) : TendstoUniformlyOn F g l K := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hk : Equicontinuous (fun i (x : K) => F i x) := by
      intro x U hU
      exact (continuous_subtype_val.tendsto x) (hF x.val U hU)
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact UniformFun.tendsto_iff_tendstoUniformly.mp
      ((hk.tendsto_uniformFun_iff_pi l (fun x : K => g x)).mpr
        (tendsto_pi_nhds.mpr fun x => hall x))
  refine ⟨⟨g, hgc⟩, ⟨heq, hall, hcompact⟩, ?_⟩
  intro h hh
  apply DFunLike.ext'
  exact h.continuous.ext_on hs hgc (fun x hx => (hh.1 hx).trans (heq hx).symm)
end Equicontinuous
