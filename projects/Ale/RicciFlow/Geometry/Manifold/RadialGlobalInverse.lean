/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.LocalHomeomorph.RadialInverse
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # A global differentiable inverse from compactly trapped radial lifts

The topological continuation theorem proves bijectivity. The native local
inverse API then upgrades the same actual map to a diffeomorphism of its
original regularity, including C¹. No smoothing or regularity upgrade is used.
-/

noncomputable section
open Function Set Manifold
open scoped ContDiff
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ P K}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  [FirstCountableTopology N] [T2Space N] [T2Space M] [PreconnectedSpace N]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : WithTop ℕ∞}

/-- A local diffeomorphism with compactly trapped coordinate radial lifts is an
actual global diffeomorphism of the same regularity. -/
theorem IsLocalDiffeomorph.exists_diffeomorph_of_radial_compact
    (F : N → M) (hF : IsLocalDiffeomorph J I n F)
    (c : Q ≃ₜ M) (x₀ : N) (hc : c 0 = F x₀)
    (hfence : ∀ y : M, ∃ K : Set N, IsCompact K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ η : ℝ → N,
        ContinuousOn η (Icc 0 t) → η 0 = x₀ →
        EqOn (F ∘ η) (fun s : ℝ => c (s • c.symm y)) (Icc 0 t) → η t ∈ K) :
    ∃ d : N ≃ₘ^n⟮J, I⟯ M, (d : N → M) = F := by
  obtain ⟨e, he⟩ := IsLocalHomeomorph.exists_homeomorph_of_radial_compact
    F hF.isLocalHomeomorph c x₀ hc hfence
  have hbij : Function.Bijective F := by
    rw [← he]
    exact e.bijective
  exact ⟨hF.diffeomorphOfBijective hbij, rfl⟩
