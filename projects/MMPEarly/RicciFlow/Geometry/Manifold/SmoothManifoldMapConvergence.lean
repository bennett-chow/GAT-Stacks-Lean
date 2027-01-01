/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothManifoldMapCoordinates
import RicciFlow.Topology.UniformSpace.LocalFamilyConvergence

/-!
# Compact-chart convergence of manifold-valued smooth maps

The probe topology is the compact-open smooth topology: arbitrary filters are
detected by compact-open convergence of the underlying maps and uniform
convergence of every genuine coordinate derivative on compact restrictions.
Target-chart containment follows from compact-open convergence itself.
-/

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace SmoothManifoldMapTopology

variable {E F M N ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- The universal property of scalar probes for every filter. -/
theorem tendsto_iff_probes (f : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) (l : Filter ι) :
    Tendsto f l (@nhds _ topology g) ↔
      ∀ u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯, Tendsto (fun p => u.comp (f p)) l (𝓝 (u.comp g)) := by
  let := topology (E := E) (M := M) (F := F) (N := N)
  let := nhdsAdjoint none (Filter.map some l)
  rw [← LocalFamilyConvergence.continuous_option_iff_tendsto f g l,
    continuous_iff_probes]
  constructor
  · intro h u
    apply (LocalFamilyConvergence.continuous_option_iff_tendsto
      (fun p => u.comp (f p)) (u.comp g) l).mp
    convert h u using 1
    funext p
    cases p <;> rfl
  · intro h u
    convert (LocalFamilyConvergence.continuous_option_iff_tendsto
      (fun p => u.comp (f p)) (u.comp g) l).mpr (h u) using 1
    funext p
    cases p <;> rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Compact-open convergence forces eventual target-chart containment on each
compact source-chart restriction whose limit image is in that chart. -/
theorem eventually_mapsTo_chart
    (f : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) (l : Filter ι)
    (hf : Tendsto (fun p => toContinuousMap (f p)) l (𝓝 (toContinuousMap g)))
    (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N)
    (K : Set E) (hK : IsCompact K) (hKa : K ⊆ a.val.target)
    (hKb : ∀ z ∈ K, g (a.val.symm z) ∈ b.val.source) :
    ∀ᶠ p in l, ∀ z ∈ K, f p (a.val.symm z) ∈ b.val.source := by
  have himage := hK.image_of_continuousOn (a.val.symm.continuousOn.mono hKa)
  have hm : MapsTo (toContinuousMap g) (a.val.symm '' K) b.val.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKb z hz
  exact (hf.eventually (ContinuousMap.eventually_mapsTo himage b.val.open_source hm)).mono
    (fun p hp z hz => hp ⟨z, hz, rfl⟩)

/-- Exact arbitrary-filter characterization of the classical compact-open smooth
topology. Compact restrictions need not have interior. -/
theorem tendsto_iff_compact_coordinateJet
    (f : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯)
    (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯) (l : Filter ι) :
    Tendsto f l (@nhds _ topology g) ↔
      Tendsto (fun p => toContinuousMap (f p)) l (𝓝 (toContinuousMap g)) ∧
      ∀ (a : SmoothMapTopology.Chart E M) (b : SmoothMapTopology.Chart F N)
        (K : Set E), IsCompact K → K ⊆ a.val.target →
        (∀ z ∈ K, g (a.val.symm z) ∈ b.val.source) → ∀ j : ℕ,
        TendstoUniformlyOn (fun p => coordinateJet a b j (f p))
          (coordinateJet a b j g) l K := by
  let := topology (E := E) (M := M) (F := F) (N := N)
  let := nhdsAdjoint none (Filter.map some l)
  let A : Option ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), N⟯ := fun p => p.elim g f
  have hoption : Continuous A ↔ Tendsto f l (𝓝 g) :=
    LocalFamilyConvergence.continuous_option_iff_tendsto f g l
  constructor
  · intro hf
    have hA := hoption.mpr hf
    have heval := (continuous_iff_coordinateJet A).mp hA
    refine ⟨continuous_toContinuousMap.tendsto g |>.comp hf, ?_⟩
    intro a b K hK hKa hKb j
    have hu := LocalFamilyConvergence.tendstoUniformlyOn_of_continuousOn
      (A := fun p z => coordinateJet a b j (A p) z)
      (isOpen_coordinateDomain a b A heval.1) (heval.2 a b j) hK
      (p := none) (fun z hz => ⟨hKa hz, hKb z hz⟩)
    exact (LocalFamilyConvergence.tendstoUniformlyOn_option_iff
      (fun p => coordinateJet a b j (A p)) l K).mp hu
  · rintro ⟨hc, hj⟩
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
    apply hoption.mp
    apply (continuous_iff_coordinateJet A).mpr
    have hC : Continuous (fun p => toContinuousMap (A p)) := by
      convert (LocalFamilyConvergence.continuous_option_iff_tendsto
        (fun p => toContinuousMap (f p)) (toContinuousMap g) l).mpr hc using 1
      funext p
      cases p <;> rfl
    have heval : Continuous (fun q : Option ι × M => A q.1 q.2) :=
      (hC.comp continuous_fst).eval continuous_snd
    refine ⟨heval, ?_⟩
    intro a b j
    have hD := isOpen_coordinateDomain a b A heval
    apply LocalFamilyConvergence.continuousOn_of_tendstoUniformlyOn
      (A := fun p z => coordinateJet a b j (A p) z) hD
    · intro p
      exact ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_coordinates a b (A p))
        (hD.preimage (_root_.continuous_const.prodMk continuous_id)) (by simp)
    · intro p K hK hKD
      cases p with
      | none =>
        exact (LocalFamilyConvergence.tendstoUniformlyOn_option_iff
          (fun p => coordinateJet a b j (A p)) l K).mpr
          (hj a b K hK (fun z hz => (hKD z hz).1) (fun z hz => (hKD z hz).2) j)
      | some p =>
        intro U hU
        rw [nhds_nhdsAdjoint_of_ne _ (Option.some_ne_none p)]
        change ∀ z ∈ K, (coordinateJet a b j (A (some p)) z,
          coordinateJet a b j (A (some p)) z) ∈ U
        intro z _
        exact refl_mem_uniformity hU

end SmoothManifoldMapTopology
