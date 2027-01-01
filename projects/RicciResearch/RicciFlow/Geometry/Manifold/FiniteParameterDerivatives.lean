/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-!
# Actual finite derivatives with manifold parameters

Joint finite regularity gives the actual iterated derivatives in a normed-space
variable, with exactly the corresponding loss of regularity. The parameter may
lie on a manifold, and no independent derivative field is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology Manifold ContDiff
variable {E F G N V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finite joint regularity gives genuine iterated derivatives in the first
variable with the exact finite loss, while retaining the manifold parameter. -/
theorem ContMDiffAt.iteratedFDeriv_fst_fin {f : E × N → V} {p : E × N}
    {n : ℕ} (hf : ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, V) n f p)
    (k m : ℕ) (hmk : m + k ≤ n) :
    ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, E [×k]→L[ℝ] V) m
      (fun q : E × N => iteratedFDeriv ℝ k (fun z => f (z, q.2)) q.1) p := by
  induction k generalizing m with
  | zero =>
    have hfm : ContMDiffAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, V) m f p :=
      hf.of_le (by exact_mod_cast (show m ≤ n by omega))
    have h := (continuousMultilinearCurryFin0 ℝ E V).symm.contDiff.contMDiff.contMDiffAt.comp p hfm
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using h
  | succ k ih =>
    have hk := ih (m + 1) (by omega)
    have hd := hk.fderiv_fst (m := (m : ℕ∞ω)) (by norm_cast)
    have h := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => E) V).symm.contDiff.contMDiff.contMDiffAt.comp p hd
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using h

/-- On original open domains the actual finite first-variable jets retain
joint finite manifold regularity; both variables stay on their original sets. -/
theorem ContMDiffOn.iteratedFDeriv_fst_fin {U : Set E} {T : Set N}
    (hU : IsOpen U) (hT : IsOpen T) {f : E × N → V} {n : ℕ}
    (hf : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, V) n f (U ×ˢ T))
    (k m : ℕ) (hmk : m + k ≤ n) :
    ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, E [×k]→L[ℝ] V) m
      (fun q : E × N => iteratedFDeriv ℝ k (fun z => f (z, q.2)) q.1) (U ×ˢ T) := by
  intro p hp
  have h := (hf.contMDiffAt ((hU.prod hT).mem_nhds hp)).iteratedFDeriv_fst_fin k m hmk
  exact h.contMDiffWithinAt
