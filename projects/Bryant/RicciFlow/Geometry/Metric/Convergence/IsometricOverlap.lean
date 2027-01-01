/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Calculus.MapConvergence.LimitIdentities

/-! # Smooth convergence of isometric overlap maps from convergence of their points -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace DifferentialGeometry.CheegerGromovCompactness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- When every spatial derivative is locally bounded, pointwise convergence
identifies all smooth subsequential limits and gives full smooth compact convergence. -/
theorem mapCInf_of_pointwise_of_bounds {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} {f₀ : E → F} (hf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) U)
    (hb : iteratedFDerivBoundsOnCompactsWithin U f)
    (hv : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    MapCInfConvergenceOnCompacts U f f₀ := by
  classical
  intro K hK hKU p ε hε
  apply eventually_atTop.mp
  by_contra hbad
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨θ,h,hθ,hsm,hc⟩ := exists_c_inf_convergent_subsequence_on hU (fun n => f (σ n))
    (fun n => hf (σ n)) (hb.comp_subseq σ)
  have heq : EqOn f₀ h U := by
    intro x hx
    have ha := MapCInfConvergenceOnCompacts.tendsto_comp hU hc (y := fun _ => x)
      tendsto_const_nhds hx
      (hsm.continuousOn x hx)
    exact tendsto_nhds_unique ((hv x hx).comp (hσ.comp hθ).tendsto_atTop) ha
  have hc' := MapCInfConvergenceOnCompacts.congr hc hU (fun _ _ _ => rfl) heq
  obtain ⟨N,hN⟩ := hc' K hK hKU p ε hε
  exact hs (θ N) (hN N le_rfl)

variable [CompleteSpace E]
open DifferentialGeometry.Analysis

/-- Exact isometry of the two varying coordinate metrics and convergence of overlap
points imply smooth convergence on compact subsets. The normalized ellipticity and
jet bounds are imposed only on the two coordinate boxes. -/
theorem mapCInf_isometric_overlaps
    (B C : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) (f : ℕ → E → E) (f₀ : E → E) {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hsize : ∃ Z : ℝ, ∀ y ∈ V, ‖y‖ ≤ Z)
    (hB : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (B n) U) (hC : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (C n) V)
    (hf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) U) (hmap : ∀ n, MapsTo (f n) U V)
    (hiso : ∀ n, ∀ x ∈ U, ∀ v w : E, B n x v w =
      C n (f n x) (fderiv ℝ (f n) x v) (fderiv ℝ (f n) x w))
    (hsym : ∀ n, ∀ y ∈ V, ∀ v w : E, C n y v w = C n y w v)
    (heB : ∀ n, ∀ x ∈ U, ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B n x v v ∧ B n x v v ≤ 2 * ‖v‖ ^ 2)
    (heC : ∀ n, ∀ y ∈ V, ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ C n y v v ∧ C n y v v ≤ 2 * ‖v‖ ^ 2)
    (hDB : ∀ j, ∃ A ≥ (0 : ℝ), ∀ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (B n) x‖ ≤ A)
    (hDC : ∀ j, ∃ A ≥ (0 : ℝ), ∀ n, ∀ y ∈ V, ‖iteratedFDeriv ℝ j (C n) y‖ ≤ A)
    (hv : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    MapCInfConvergenceOnCompacts U f f₀ := by
  choose A hA hA' using hDB
  choose D hD hD' using hDC
  exact mapCInf_of_pointwise_of_bounds hU hf (MetricIsometry.isom_bounds_on B C f U V hU hV
    hsize hB hC hf hmap hiso hsym heB heC A D hA hD (fun n j => hA' j n) (fun n j => hD' j n)) hv

end DifferentialGeometry.CheegerGromovCompactness
