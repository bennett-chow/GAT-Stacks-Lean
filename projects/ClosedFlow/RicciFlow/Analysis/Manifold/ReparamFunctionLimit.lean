/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.FiniteComposition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.EventualCongruence
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # `C^∞` function limits under near-identity reparametrizations of a manifold

On a manifold `N` modelled on `ℝ^d`, let `f_j → q` in `C^∞` in every chart, with `f_j` smooth
near each compact set eventually, and let `h_j : N → N` be smooth near each compact set
eventually, mapping chart compacta into the chart source eventually, with `h_j → id` in `C^∞`
in every chart. If `G_j = f_j ∘ h_j` on each compact set eventually, then `G_j → q` in `C^∞` in
every chart (`mapCInfConvergenceOnCompacts_of_reparam`).

The smoothness of the `f_j` near compact sets is needed: `MapCInfConvergenceOnCompacts` is
phrased with Mathlib's `iteratedFDeriv`, whose junk value `0` at points of
non-differentiability is not preserved under a nonlinear change of variables. (In dimension
one, `f_j = q + e_j` with `e_j` discontinuous at one point and `e_j'` nowhere differentiable
can have `iteratedFDeriv` of `e_j` small to all orders while `(q + e_j) ∘ h_j - q` has second
derivative `1` at that point.)

The proof is `mapCPConvergenceOn_comp_of_eventually_contDiffOn` in the chart, with
`B_j = c ∘ h_j ∘ c⁻¹ → id` and `A_j = f_j ∘ c⁻¹ → q ∘ c⁻¹`, followed by a congruence on an open
neighbourhood of the compact set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- **`C^∞` function limits survive near-identity reparametrizations.** -/
theorem mapCInfConvergenceOnCompacts_of_reparam {f G : ℕ → N → ℝ} {h : ℕ → N → N}
    {q : N → ℝ} (hq : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ q)
    (hf : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun j z => f j (c.symm z)) (fun z => q (c.symm z)))
    (hfs : ∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ j in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f j) U)
    (hsm : ∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ j in atTop, ContMDiffOn (𝓡 d) (𝓡 d) ∞ (h j) U)
    (hsrc : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ K ⊆ c.target, IsCompact K →
      ∀ᶠ j in atTop, ∀ z ∈ K, h j (c.symm z) ∈ c.source)
    (hconv : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N,
      MapCInfConvergenceOnCompacts c.target (fun j z => c (h j (c.symm z))) id)
    (hG : ∀ K : Set N, IsCompact K → ∀ᶠ j in atTop, ∀ x ∈ K, G j x = f j (h j x))
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) :
    MapCInfConvergenceOnCompacts c.target (fun j z => G j (c.symm z))
      (fun z => q (c.symm z)) := by
  have hsymm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hle : ∀ p : ℕ, ((p : ℕ∞) : WithTop ℕ∞) ≤ ∞ := fun p => by exact_mod_cast le_top
  have himg : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L → L ⊆ c.target →
      IsCompact (c.symm '' L) := fun L hL hLt =>
    hL.image_of_continuousOn (c.continuousOn_symm.mono hLt)
  intro K hK hKt p
  obtain ⟨W, hW, hKW, hWt, hWc⟩ := exists_open_between_and_isCompact_closure hK c.open_target hKt
  have key : MapCPConvergenceOn K p (fun j z => f j (c.symm (c (h j (c.symm z)))))
      (fun z => q (c.symm (id z))) := by
    refine mapCPConvergenceOn_comp_of_eventually_contDiffOn (U := c.target) (V := c.target)
      (B := fun j z => c (h j (c.symm z))) (Binf := id) (A := fun j y => f j (c.symm y))
      (Ainf := fun y => q (c.symm y)) c.open_target c.open_target
      (fun L hL hLt => hconv c hc L hL hLt p) (fun S hS hSt => hf c hc S hS hSt p)
      (fun L hL hLt => ?_) contDiffOn_id (fun S hS hSt => ?_) ?_ (mapsTo_id _) hK hKt
    · obtain ⟨U, -, hLU, hev⟩ := hsm _ (himg L hL hLt)
      filter_upwards [hev, hsrc c hc L hLt hL] with j hj hj'
      have hin : ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun z => h j (c.symm z)) L :=
        hj.comp (hsymm.mono hLt) fun z hz => hLU ⟨z, hz, rfl⟩
      exact (contMDiffOn_iff_contDiffOn.mp (hcs.comp hin fun z hz => hj' z hz)).of_le (hle p)
    · obtain ⟨U, -, hSU, hev⟩ := hfs _ (himg S hS hSt)
      filter_upwards [hev] with j hj
      exact (contMDiffOn_iff_contDiffOn.mp
        (hj.comp (hsymm.mono hSt) fun z hz => hSU ⟨z, hz, rfl⟩)).of_le (hle p)
    · exact (contMDiffOn_iff_contDiffOn.mp (hq.comp_contMDiffOn hsymm)).of_le (hle p)
  refine key.congr_eventually hW hKW ?_ fun _ _ => rfl
  filter_upwards [hG _ (himg _ hWc hWt), hsrc c hc _ hWt hWc] with j hj hj'
  intro z hz
  change G j (c.symm z) = f j (c.symm (c (h j (c.symm z))))
  rw [c.left_inv (hj' z (subset_closure hz)), hj _ ⟨z, subset_closure hz, rfl⟩]

end RicciFlow.Analysis.Manifold
