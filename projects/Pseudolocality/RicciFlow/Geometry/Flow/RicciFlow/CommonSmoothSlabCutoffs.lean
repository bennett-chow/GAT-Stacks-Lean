/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.SmoothExhaustionTransport
import RicciFlow.Geometry.Operator.SmoothCutoffBounds
import RicciFlow.Analysis.Manifold.ProperSmoothCutoffs
import RicciFlow.Analysis.Cutoff.SmoothProfileBounds

/-! # One explicit smooth cutoff sequence on all slices of a Ricci-flow slab -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Manifold RicciFlow.Analysis.Cutoff
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- One actual profile and one supplied smooth proper function give one common
smooth compact cutoff sequence with uniform inverse-radius gradient and absolute
Laplacian bounds on all slices. The sole unconstructed geometric input is the
reference proper function with its two-sided Hessian bound. -/
theorem IsRicciFlowOn.common_smooth_cutoffs_on_slab
    {g : ℝ → SmoothRiemannianMetric I M} {a σ b T B C : ℝ}
    (hg : IsRicciFlowOn g (Icc a T)) (haσ : a < σ) (hσb : σ < b) (hbT : b < T)
    (hc : RiemannianMetricComplete (g a)) (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a T, ∀ x : M, normSq0S (g t) x 4 (metricRm04At (g t) x) ≤ B)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hproper : IsProperMap ρ)
    (hρ1 : ∀ x, 1 ≤ ρ x) (hC : 0 ≤ C)
    (hgrad : ∀ x, (g σ).inner x (gradientFun (g σ) ρ x) (gradientFun (g σ) ρ x) ≤ C)
    (hhess : ∀ x, ∀ v : TangentSpace I x, |hessFun (g σ) ρ x v v| ≤ C * (g σ).inner x v v) :
    let χ := fun n : ℕ => fun x : M => smoothRelativeProfile (ρ x / (n + 1 : ℝ))
    (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      (∀ x, χ n x ∈ Icc (0 : ℝ) 1) ∧
      tsupport (χ n) ⊆ ρ ⁻¹' Icc (1 : ℝ) (2 * (n + 1))) ∧
    (∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, EqOn (χ n) (fun _ => 1) K) ∧
    ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ ∀ n : ℕ, ∀ t ∈ Icc σ b, ∀ x : M,
      Real.sqrt ((g t).inner x (gradientFun (g t) (χ n) x) (gradientFun (g t) (χ n) x)) ≤
        A / (n + 1 : ℝ) ∧
      |laplacian (LeviCivita (g t)) (g t) (χ n) x| ≤ L / (n + 1 : ℝ) := by
  have hcut := proper_smooth_cutoff_sequence hρ hproper hρ1 smoothRelativeProfile_contDiff
    smoothRelativeProfile_mem_Icc (fun _ => smoothRelativeProfile_eq_one)
    (fun _ => smoothRelativeProfile_eq_zero)
  refine ⟨hcut.1, hcut.2, ?_⟩
  obtain ⟨G, H, hG, hH, hbound⟩ := hg.uniform_smooth_function_bounds_on_slab
    haσ hσb hbT hc hB hRm hρ hC hgrad hhess
  obtain ⟨D, hD, hD₁, hD₂⟩ := smoothRelativeProfile_absolute_derivative_bounds
  refine ⟨D * Real.sqrt G, D * ((Module.finrank ℝ E : ℝ) * H + G), by positivity,
    by positivity, ?_⟩
  intro n t ht x
  have hn : (1 : ℝ) ≤ n + 1 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hχ := smooth_cutoff_gradient_laplacian_bounds (g t) hρ smoothRelativeProfile_contDiff
    hD.le (Real.sqrt_nonneg G) hn hD₁ hD₂
    (fun y => by simpa only [Real.sq_sqrt hG] using (hbound t ht y).1)
    (fun y => (hbound t ht y).2.2) x
  simpa only [Real.sq_sqrt hG] using hχ

end RicciFlow.Geometry.Flow
