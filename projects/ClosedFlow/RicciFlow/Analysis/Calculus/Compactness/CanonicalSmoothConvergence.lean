/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Eventual jet convergence in the pinned compact smooth-convergence API

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `mapCInfConvergenceOnCompacts_of_eventual_uniform_jets`
from `mapCPConvergenceOn_of_tendstoUniformlyOn` in
`Analysis/Calculus/MapConvergence/Composition.lean`. Changes: the argument (uniform convergence of
the jets order by order, then the finitely many orders together) is followed for convergence of all
orders on the compact subsets of an open set; the proof text is rewritten.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local uniform convergence of all actual derivatives gives the pinned
compact smooth-convergence predicate even when smoothness starts only eventually. -/
theorem mapCInfConvergenceOnCompacts_of_eventual_uniform_jets
    {U : Set E} (hU : IsOpen U) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U)
    (hg : ContDiffOn ℝ ∞ g U)
    (hlim : ∀ K, IsCompact K → K ⊆ U → ∀ q, TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ q (f n)) (iteratedFDeriv ℝ q g) atTop K) :
    MapCInfConvergenceOnCompacts U f g := by
  intro K hK hKU p ε hε
  have horder (r : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ K, mapDerivNorm r (f n) g x ≤ ε := by
    filter_upwards [hf, tendstoUniformlyOn_iff.mp (hlim K hK hKU r) ε hε] with n hn hclose
    intro x hx
    have hfn : ContDiffAt ℝ r (f n) x :=
      (hn.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast le_top)
    have hgn : ContDiffAt ℝ r g x :=
      (hg.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ r (f n - g) x‖ ≤ ε
    rw [iteratedFDeriv_sub_apply hfn hgn]
    simpa only [dist_eq_norm, norm_sub_rev] using (hclose x hx).le
  have hfinite : ∀ᶠ n in atTop, ∀ r ∈ Iic p, ∀ x ∈ K, mapDerivNorm r (f n) g x ≤ ε :=
    (finite_Iic p).eventually_all.mpr (fun r _ => horder r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfinite
  exact ⟨N, fun n hn r hr x hx => hN n hn r hr x hx⟩

/-- Full within-jet convergence on a set implies standard compact smooth
convergence in its interior. No assertion of a future-time extension is used. -/
theorem mapCInfConvergenceOnCompacts_interior_of_within_jets
    (S : Set E) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) S)
    (hg : ContDiffOn ℝ ∞ g S)
    (hlim : ∀ q, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ q (f n) S)
      (iteratedFDerivWithin ℝ q g S) atTop S) :
    MapCInfConvergenceOnCompacts (interior S) f g := by
  apply mapCInfConvergenceOnCompacts_of_eventual_uniform_jets isOpen_interior f g
    (hf.mono (fun _ hn => hn.mono interior_subset)) (hg.mono interior_subset)
  intro K _ hK q
  have heq (v : E → F) {x : E} (hx : x ∈ K) :
      iteratedFDerivWithin ℝ q v S x = iteratedFDeriv ℝ q v x := by
    rw [← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_congr_set
      (eventuallyEqSet_univ.mpr (mem_interior_iff_mem_nhds.mp (hK hx))) q
  refine ((hlim q).mono (hK.trans interior_subset)).congr
    (Eventually.of_forall (fun n x hx => heq (f n) hx)) |>.congr_right ?_
  intro x hx
  exact heq g hx

end RicciFlow.Analysis.Calculus.Compactness
