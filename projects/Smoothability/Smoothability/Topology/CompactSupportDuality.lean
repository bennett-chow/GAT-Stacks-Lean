/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopFundamentalClass
public import DifferentialGeometry.Topology.Homology.CompactlySupportedCohomology.Manifold

/-! # Compact-support duality from actual local homology generators

On a simply connected topological manifold, the previously constructed local
generators determine compatible fundamental classes on every compact support.
The existing cap-product duality theorem then applies to those actual classes.
-/

public section
noncomputable section

open Set TopologicalSpace DifferentialGeometry.Topology

namespace Smoothability.TopOrientation

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [SimplyConnectedSpace X]

/-- Actual compact fundamental classes, with restriction compatibility and local generators. -/
theorem exists_compact_fundamental_family :
    ∃ c : ∀ K : Compacts X,
        integralRelativeHomology (Module.finrank ℝ E) (K : Set X)ᶜ,
      (∀ (K L : Compacts X) (h : K ≤ L),
        integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id X)
          (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h) (c L) = c K) ∧
      ∀ p : X, Function.Bijective (fun z : ℤ => z • c {p}) := by
  obtain ⟨μ, hgen, hlocal⟩ := exists_locally_realized_generator_family (E := E) (X := X)
  have hex (K : Compacts X) :
      ∃! a : integralRelativeHomology (Module.finrank ℝ E) (K : Set X)ᶜ,
        ∀ x (hx : x ∈ K), pointRestriction (Module.finrank ℝ E) K x hx a = μ x := by
    apply exists_unique_compact_class_of_locally_realized_family
      (E := E) (Module.finrank ℝ E) le_rfl K K.isCompact μ
    intro x _
    obtain ⟨L, hL, hxL, a, ha⟩ := hlocal x
    exact ⟨L, hL, hxL, a, fun y hy => ha y hy.2⟩
  choose c hc using fun K => (hex K).exists
  refine ⟨c, ?_, ?_⟩
  · intro K L h
    apply (hex K).unique
    · intro x hx
      exact (pointRestriction_restrict (Module.finrank ℝ E) h x hx (c L)).trans
        (hc L x (h hx))
    · exact hc K
  · intro p
    have hp := hc {p} p (mem_singleton p)
    have hid : pointRestriction (Module.finrank ℝ E) ({p} : Set X) p (mem_singleton p) =
        LinearMap.id := integralRelativeHomologyMap_id _ _
    erw [hid, LinearMap.id_apply] at hp
    simpa only [hp] using hgen p

/-- Compactly supported cohomology is isomorphic to complementary ordinary homology,
through the original cap product and an actual fundamental family. -/
theorem exists_compactSupportCapEquiv (k m : ℕ) (hkm : k + m = Module.finrank ℝ E) :
    ∃ c : ∀ K : Compacts X, integralRelativeHomology (k + m) (K : Set X)ᶜ,
      ∃ e : integralCompactlySupportedCohomology k X ≃ₗ[ℤ] integralSingularHomology m X,
        ∀ (K : Compacts X) (a : integralRelativeCohomology k (K : Set X)ᶜ),
          e (integralRelativeToCompactlySupportedCohomology k K a) =
            integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a (c K) := by
  have hex := exists_compact_fundamental_family (E := E) (X := X)
  rw [← hkm] at hex
  obtain ⟨c, hc, hp⟩ := hex
  obtain ⟨D, ⟨hD, hbij⟩, _⟩ :=
    exists_unique_integralCompactlySupportedCohomology_cap_bijective_of_chartedSpace
      (E := E) k m hkm c hc hp
  exact ⟨c, LinearEquiv.ofBijective D hbij, hD⟩

end Smoothability.TopOrientation
