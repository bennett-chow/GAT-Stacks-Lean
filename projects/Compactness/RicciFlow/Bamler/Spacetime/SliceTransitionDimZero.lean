/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTransition

/-!
# Slice transitions of dimension-0 charts are time independent

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12
(TeX l.4969–4990) and Claim 9.12.1. Plan: scout S-GS.

If every regular chart with a point and a time has dimension `0`, slice transitions are time
independent (`transitionsTimeIndependent_of_forall_dim_eq_zero`): chart manifolds are discrete,
so `ψ({z} × I'_ψ)` is open, and the continuous curve `s ↦ φ(y, s)` stays in it near `t`. Only
Definition 9.11 (2) is used. The time guard `(_ : φ.times)` matters: a chart with empty time set
satisfies (2)–(5) vacuously in every dimension, so without it the hypothesis would hold for no
flow.

The theorem is **P**.
-/

open Set Filter Topology

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

/-- **Claim 9.12.1 for flows whose regular charts have dimension `0`** (Thm 9.12, Claim 9.12.1,
TeX l.4969–4990; plan S-GS): slice transitions are time independent, with `χ` constant and
`U = {y}`. -/
theorem transitionsTimeIndependent_of_forall_dim_eq_zero {F : MetricFlow.{u} I}
    (h : ∀ (φ : F.RegularChart) (_ : φ.Carrier) (_ : φ.times), φ.dim = 0) :
    F.TransitionsTimeIndependent := by
  intro φ ψ y z t htφ htψ hyz
  set S := ψ.toSpaceTime '' ({z} ×ˢ univ)
  have hSo : IsOpen S := ψ.isOpenEmbedding_toSpaceTime.isOpenMap _
    ((RicciFlow.Geometry.isOpen_singleton_of_eq_zero (h ψ z ⟨t, htψ.1⟩) z).prod isOpen_univ)
  have hc : Continuous fun s : φ.times => φ.toSpaceTime (y, s) :=
    φ.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 (hSo.preimage hc)
  have htV : t ∈ V := by
    have hmem : (⟨t, htφ.1⟩ : φ.times) ∈ (fun s : φ.times => φ.toSpaceTime (y, s)) ⁻¹' S :=
      ⟨(z, ⟨t, htψ.1⟩), ⟨rfl, mem_univ _⟩, hyz.symm⟩
    rw [← hVeq] at hmem
    exact hmem
  refine ⟨fun _ => z, {y},
    (RicciFlow.Geometry.isOpen_singleton_of_eq_zero (h φ y ⟨t, htφ.1⟩) y).mem_nhds rfl, V,
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds htV), ?_⟩
  intro a ha s hsφ hsψ hsV
  rw [mem_singleton_iff.1 ha]
  have hmem : (⟨s, hsφ⟩ : φ.times) ∈ (fun s : φ.times => φ.toSpaceTime (y, s)) ⁻¹' S := by
    rw [← hVeq]
    exact hsV
  obtain ⟨⟨z', s'⟩, ⟨hz', -⟩, he⟩ := hmem
  rw [mem_singleton_iff] at hz'
  subst hz'
  obtain rfl : s' = ⟨s, hsψ⟩ :=
    Subtype.ext (congrArg (fun x : F.SpaceTime => (x.time : ℝ)) he)
  exact he.symm

end Bamler.MetricFlow
