/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpaceRiemannian
import DifferentialGeometry.Topology.LocalLipschitzVariation

/-! Local distance preservation globalizes on actual length spaces. This is
the metric step turning the native regular slice atlas into the complete
smooth realization of an entirely regular time slice. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

/-- A continuous locally one-Lipschitz map of a length space is globally
one-Lipschitz, including infinite distances and disconnected spaces. -/
theorem edist_le_of_locally_one_lipschitz
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : IsLengthSpace X) (f : X → Y) (hf : Continuous f)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith 1 f U) (x y : X) :
    edist (f x) (f y) ≤ edist x y := by
  rw [hX x y]
  refine le_iInf fun γ => ?_
  have hext : (γ.map hf).extend = f ∘ γ.extend := by
    ext t
    simp [Path.extend, IccExtend]
  have hv := DifferentialGeometry.Topology.eVariationOn_comp_le_of_locally_lipschitzOn
    (a := 0) (b := 1) (C := 1) γ.continuous_extend.continuousOn (fun x _ => hlocal x)
  calc
    edist (f x) (f y) ≤ (γ.map hf).eLength := (γ.map hf).edist_le_eLength
    _ = eVariationOn (f ∘ γ.extend) (Icc (0 : ℝ) 1) := by rw [Path.eLength, hext]
    _ ≤ 1 * eVariationOn γ.extend (Icc (0 : ℝ) 1) := hv
    _ = γ.eLength := one_mul _

/-- A homeomorphism locally preserving actual distances between two length
spaces is a genuine global metric isometry. -/
theorem isometry_of_homeomorph_local_edist
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : IsLengthSpace X) (hY : IsLengthSpace Y) (e : X ≃ₜ Y)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, edist (e a) (e b) = edist a b) :
    Isometry e := by
  have hf (x : X) : ∃ U ∈ 𝓝 x, LipschitzOnWith 1 e U := by
    obtain ⟨U,hU,he⟩ := hlocal x
    exact ⟨U,hU,fun a ha b hb => by simpa only [ENNReal.coe_one, one_mul] using (he a ha b hb).le⟩
  have hg (y : Y) : ∃ U ∈ 𝓝 y, LipschitzOnWith 1 e.symm U := by
    obtain ⟨U,hU,he⟩ := hlocal (e.symm y)
    refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro a ha b hb
    simpa only [ENNReal.coe_one, one_mul, e.apply_symm_apply] using
      (he (e.symm a) ha (e.symm b) hb).ge
  intro x y
  apply le_antisymm (edist_le_of_locally_one_lipschitz hX e e.continuous hf x y)
  simpa only [e.symm_apply_apply] using
    edist_le_of_locally_one_lipschitz hY e.symm e.symm.continuous hg (e x) (e y)

end RicciFlow.VolumeDichotomy
