/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Group.Basic

/-! # Global continuation from locally constant translation changes

Local group-valued maps with locally constant translation changes define an
actual bundle with discrete group fiber. Its projection is an actual covering.
Lifting the identity on a simply connected base produces a global map locally
equal to a left translate of every original local map.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology
namespace Topology.Development
variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace X] {G : Type*} [Group G] {ι : Type*}

/-- Local maps whose right quotients are locally constant on overlaps admit
normalized global continuation on a simply connected base. The discrete-fiber
covering and its global section are constructed from the actual transition maps. -/
theorem exists_global_map_of_locally_constant_transitions
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : ι → X → G)
    (htrans : ∀ i j x, x ∈ U i ∩ U j →
      ∀ᶠ y in 𝓝 x, f i y * (f j y)⁻¹ = f i x * (f j x)⁻¹)
    (p : X) (g₀ : G) :
    ∃ F : X → G, F p = g₀ ∧ ∀ i x, x ∈ U i →
      ∃ a : G, ∀ᶠ y in 𝓝 x, F y = a * f i y := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  choose index hindex using hcover
  let Z : FiberBundleCore ι X G := {
    baseSet := U
    isOpen_baseSet := hU
    indexAt := index
    mem_baseSet_at := hindex
    coordChange := fun i j x a => a * (f i x * (f j x)⁻¹)
    coordChange_self := fun _ _ _ _ => by simp
    continuousOn_coordChange := by
      intro i j q hq
      have ht : ContinuousAt (fun x => f i x * (f j x)⁻¹) q.1 :=
        tendsto_nhds_of_eventually_eq (htrans i j q.1 hq.1)
      exact (continuousAt_snd.mul (ht.comp continuousAt_fst)).continuousWithinAt
    coordChange_comp := fun _ _ _ _ _ _ => by simp [mul_assoc] }
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  let e₀ : Z.TotalSpace := ⟨p, g₀ * (f (index p) p)⁻¹⟩
  obtain ⟨σ, hσ, _⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) p e₀ rfl
  have hbase (x : X) : (σ x).proj = x := congrFun hσ.2 x
  let F : X → G := fun x => (show G from (σ x).2) * f (index x) x
  have heval (i : ι) (x : X) : F x = (Z.localTriv i (σ x)).2 * f i x := by
    change (show G from (σ x).2) * f (index x) x =
      ((show G from (σ x).2) * (f (index (σ x).proj) (σ x).proj * (f i (σ x).proj)⁻¹)) * f i x
    rw [hbase]
    simp [mul_assoc]
  refine ⟨F, ?_, ?_⟩
  · change (show G from (σ p).2) * f (index p) p = g₀
    rw [hσ.1]
    simp [e₀, mul_assoc]
  · intro i x hx
    have hmem : σ x ∈ (Z.localTriv i).source := by
      change (σ x).proj ∈ U i
      rw [hbase]
      exact hx
    have hA : ContinuousAt (fun y => (Z.localTriv i (σ y)).2) x :=
      ((Z.localTriv i).toOpenPartialHomeomorph.continuousAt hmem).snd.comp
        σ.continuous.continuousAt
    refine ⟨(Z.localTriv i (σ x)).2, ?_⟩
    have hevent := hA ((isOpen_discrete {(Z.localTriv i (σ x)).2}).mem_nhds (by simp))
    filter_upwards [hevent] with y hy
    exact (heval i y).trans (congrArg (fun a => a * f i y) (Set.mem_singleton_iff.mp hy))

end Topology.Development
