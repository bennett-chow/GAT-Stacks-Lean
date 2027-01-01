/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Actual derivatives with manifold parameters

A derivative in a normed-space variable has a fixed linear target, even when
its parameter lies on a manifold. These statements retain the actual Fréchet
and iterated Fréchet derivatives; no auxiliary derivative family is supplied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual derivative in a normed-space variable is jointly manifold smooth,
with one derivative of regularity lost. The second variable may lie on a manifold. -/
theorem ContMDiffAt.fderiv_fst {f : E × N → V} {p : E × N} {m n : ℕ∞ω}
    (hf : ContMDiffAt ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) n f p)
    (hmn : m + 1 ≤ n) :
    ContMDiffAt ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, E →L[ℝ] V) m
      (fun q : E × N => fderiv ℝ (fun z => f (z, q.2)) q.1) p := by
  have harg : ContMDiffAt (((𝓘(ℝ, E)).prod J).prod 𝓘(ℝ, E))
      ((𝓘(ℝ, E)).prod J) n (fun q : (E × N) × E => (q.2, q.1.2)) (p, p.1) :=
    contMDiffAt_snd.prodMk contMDiffAt_fst.snd
  have hh := hf.comp (p, p.1) harg
  have hd := ContMDiffAt.mfderiv (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V))
    (J := (𝓘(ℝ, E)).prod J) (hf := hh)
    (fun (q : E × N) (z : E) => f (z, q.2)) Prod.fst contMDiffAt_fst hmn
  have he : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, V) Prod.fst
      (fun q : E × N => f (q.1, q.2))
      (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun z => f (z, q.2)) q.1) p =
      (fun q : E × N => fderiv ℝ (fun z => f (z, q.2)) q.1) := by
    ext q v
    rw [inTangentCoordinates_eq_mfderiv_comp_abuse]
    · simp only [mfld_simps, mfderiv_eq_fderiv, fderiv_id]
      rfl
    · exact mem_univ _
    · exact mem_univ _
  rw [he] at hd
  exact hd

/-- All actual derivatives in the first variable of a smooth mixed family remain
jointly smooth on the open first-variable domain. -/
theorem ContMDiffOn.iteratedFDeriv_fst {U : Set E} (hU : IsOpen U) {f : E × N → V}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) ∞ f (U ×ˢ univ)) (n : ℕ) :
    ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, E [×n]→L[ℝ] V) ∞
      (fun p : E × N => iteratedFDeriv ℝ n (fun z => f (z, p.2)) p.1) (U ×ˢ univ) := by
  induction n with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.contDiff.contMDiff.comp_contMDiffOn hf
  | succ n ih =>
    intro p hp
    have hh := ContMDiffAt.fderiv_fst
      (ih.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)) (m := ∞) (by simp)
    have h := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => E) V).symm.contDiff.contMDiff.contMDiffAt.comp p hh
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
      h.contMDiffWithinAt
