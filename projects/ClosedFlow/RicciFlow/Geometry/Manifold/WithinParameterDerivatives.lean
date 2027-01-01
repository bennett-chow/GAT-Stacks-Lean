/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-! # Actual within-derivatives with manifold parameters -/
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
variable {E F G N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual first-variable within-derivatives remain jointly manifold smooth on
an arbitrary unique-differentiation set, with one order of regularity lost. -/
theorem ContMDiffWithinAt.fderivWithin_fst {U : Set E} (hU : UniqueDiffOn ℝ U)
    {f : E × N → V} {p : E × N} (hp : p.1 ∈ U) {m n : ℕ∞ω}
    (hf : ContMDiffWithinAt ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) n f (U ×ˢ univ) p)
    (hmn : m + 1 ≤ n) :
    ContMDiffWithinAt ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, E →L[ℝ] V) m
      (fun q : E × N => fderivWithin ℝ (fun z => f (z, q.2)) U q.1) (U ×ˢ univ) p := by
  have harg : ContMDiffWithinAt (((𝓘(ℝ, E)).prod J).prod 𝓘(ℝ, E))
      ((𝓘(ℝ, E)).prod J) n (fun q : (E × N) × E => (q.2, q.1.2))
      ((U ×ˢ univ) ×ˢ U) (p, p.1) :=
    contMDiffWithinAt_snd.prodMk contMDiffWithinAt_fst.snd
  have hh : ContMDiffWithinAt (((𝓘(ℝ, E)).prod J).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) n
      (fun q : (E × N) × E => f (q.2, q.1.2)) ((U ×ˢ univ) ×ˢ U) (p, p.1) := by
    apply hf.comp (p, p.1) harg
    intro q hq
    exact ⟨hq.2, mem_univ _⟩
  have hd := ContMDiffWithinAt.mfderivWithin (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V))
    (J := (𝓘(ℝ, E)).prod J) (f := fun (q : E × N) (z : E) => f (z, q.2))
    (g := Prod.fst) hh contMDiffWithinAt_fst ⟨hp, mem_univ _⟩
    (fun _ hq => hq.1) hmn hU.uniqueMDiffOn
  have he : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, V) Prod.fst
      (fun q : E × N => f (q.1, q.2))
      (fun q => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, V) (fun z => f (z, q.2)) U q.1) p =
      (fun q : E × N => fderivWithin ℝ (fun z => f (z, q.2)) U q.1) := by
    ext q v
    rw [inTangentCoordinates_eq_mfderiv_comp_abuse]
    · simp only [mfld_simps, mfderiv_eq_fderiv, mfderivWithin_eq_fderivWithin,
        fderivWithin_univ, fderiv_id]
      rfl
    · exact mem_univ _
    · exact mem_univ _
  rw [he] at hd
  exact hd

/-- Every actual first-variable within-jet is jointly smooth with its manifold
sample variable, retaining all boundary faces of the first-variable domain. -/
theorem ContMDiffOn.iteratedFDerivWithin_fst {U : Set E} (hU : UniqueDiffOn ℝ U)
    {f : E × N → V}
    (hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) ∞ f (U ×ˢ univ)) (n : ℕ) :
    ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, E [×n]→L[ℝ] V) ∞
      (fun p : E × N => iteratedFDerivWithin ℝ n (fun z => f (z, p.2)) U p.1)
      (U ×ˢ univ) := by
  induction n with
  | zero =>
    simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E V).symm.contDiff.contMDiff.comp_contMDiffOn hf
  | succ n ih =>
    intro p hp
    have hh := ContMDiffWithinAt.fderivWithin_fst hU hp.1 (ih p hp) (m := ∞) (by simp)
    have h := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => E) V).symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt p hh
    simpa only [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_def] using h
