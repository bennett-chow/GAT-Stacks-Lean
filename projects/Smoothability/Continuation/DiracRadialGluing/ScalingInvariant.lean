import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.UnitInterval

/-! # Scaling-invariant neighborhoods in an original chart -/

open Set

namespace OpenPartialHomeomorph

/-- A neighborhood of the zero section can be restricted inside an original chart so
that its image stays in a prescribed open set and it is invariant under scaling by `[0,1]`.
Only a continuous real action preserving zero is needed; no norm or dimension is imposed. -/
theorem exists_scaling_invariant_neighborhood
    {X E Y : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [Zero E] [MulAction ℝ E] [ContinuousSMul ℝ E]
    (hzero : ∀ t : ℝ, t • (0 : E) = 0)
    (χ : OpenPartialHomeomorph (X × E) Y) (x₀ : X)
    (hx : (x₀, 0) ∈ χ.source) {V : Set Y} (hV : IsOpen V)
    (hχV : χ (x₀, 0) ∈ V) :
    ∃ W : Set (X × E), IsOpen W ∧ (x₀, 0) ∈ W ∧ W ⊆ χ.source ∧
      MapsTo χ W V ∧ ∀ p ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t • p.2) ∈ W := by
  let R : C((X × E) × ℝ, X × E) :=
    ⟨fun q => (q.1.1, q.2 • q.1.2),
      continuous_fst.fst.prodMk (continuous_snd.smul continuous_fst.snd)⟩
  let B : Set (X × E) := χ.source ∩ χ ⁻¹' V
  have hB : IsOpen B := χ.isOpen_inter_preimage hV
  let W : Set (X × E) := {p | MapsTo (R.curry p) (Icc (0 : ℝ) 1) B}
  have hW : IsOpen W :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hB).preimage R.curry.continuous
  have hcenter : (x₀, (0 : E)) ∈ W := by
    intro t ht
    change (x₀, t • (0 : E)) ∈ B
    simpa only [hzero] using (show (x₀, (0 : E)) ∈ B from ⟨hx, hχV⟩)
  have hWB (p : X × E) (hp : p ∈ W) : p ∈ B := by
    have h := hp unitInterval.one_mem
    change (p.1, (1 : ℝ) • p.2) ∈ B at h
    simpa only [one_smul] using h
  refine ⟨W, hW, hcenter, fun p hp => (hWB p hp).1,
    fun p hp => (hWB p hp).2, ?_⟩
  intro p hp t ht
  change MapsTo (R.curry (p.1, t • p.2)) (Icc (0 : ℝ) 1) B
  intro r hr
  have h := hp (unitInterval.mul_mem hr ht)
  change (p.1, (r * t) • p.2) ∈ B at h
  change (p.1, r • (t • p.2)) ∈ B
  simpa only [smul_smul] using h

end OpenPartialHomeomorph
