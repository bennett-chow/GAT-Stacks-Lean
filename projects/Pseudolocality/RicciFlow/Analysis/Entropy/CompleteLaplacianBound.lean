/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.CompleteTraceBound
import RicciFlow.Analysis.Entropy.TraceLaplacian

/-! # Complete conjugate density Laplacian bound, including the oldest face -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Flow RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Continuity retains the oldest time face in the actual trace bound. -/
theorem complete_perelman_trace_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b B₀ : ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hB₀ : 0 ≤ B₀)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B₀)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ))
    (hpos : ∀ s ∈ Ioc 0 (b - a), ∀ x, 0 < u s x)
    (hheat : ∀ s ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita (g (b - s))) (g (b - s)) (u s) x -
        metricScalarAt (g (b - s)) x * u s x) s)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 (b - a)) (x : M) :
    τ * slicePerelmanTrace (g (b - τ)) (u τ) τ x ≤
      2 * (Module.finrank ℝ E : ℝ) ^ 2 * B₀ * τ + 16 * (Module.finrank ℝ E : ℝ) := by
  have hlt : τ / 2 < b - a := by linarith [hτ.1, hτ.2]
  have hsub : Icc (τ / 2) (b - a) ⊆ Ioc 0 (b - a) := by
    intro r hr
    exact ⟨by linarith [hτ.1, hr.1], hr.2⟩
  have hBc := (actual_perelman_trace_contMDiffOn g hflow Set.Subset.rfl u hu hpos).continuousOn
  have htime : ContinuousOn (fun r => slicePerelmanTrace (g (b - r)) (u r) r x)
      (Ioc 0 (b - a)) :=
    hBc.comp (f := fun r : ℝ => (r, x))
      (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (fun r hr => ⟨hr, mem_univ x⟩)
  have hlhs : ContinuousOn
      (fun r => r * slicePerelmanTrace (g (b - r)) (u r) r x) (Icc (τ / 2) (b - a)) :=
    (continuousOn_id.mul htime).mono hsub
  have hrhs : Continuous (fun r : ℝ =>
      2 * (Module.finrank ℝ E : ℝ) ^ 2 * B₀ * r + 16 * (Module.finrank ℝ E : ℝ)) := by
    fun_prop
  have hclosure : closure (Ioo (τ / 2) (b - a)) = Icc (τ / 2) (b - a) :=
    closure_Ioo hlt.ne
  have hlhsc : ContinuousOn
      (fun r => r * slicePerelmanTrace (g (b - r)) (u r) r x)
      (closure (Ioo (τ / 2) (b - a))) := by
    rw [hclosure]
    exact hlhs
  have hmem : τ ∈ closure (Ioo (τ / 2) (b - a)) := by
    rw [hclosure]
    exact ⟨by linarith [hτ.1], hτ.2⟩
  apply le_on_closure (s := Ioo (τ / 2) (b - a)) _ hlhsc hrhs.continuousOn hmem
  intro r hr
  exact complete_perelman_trace_bound_interior g hn hB₀ hflow hc hRm u hu hpos hheat
    ⟨by linarith [hr.1, hτ.1], hr.2⟩ x

/-- Every positive smooth conjugate solution on the actual complete flow has
an explicit density Laplacian lower bound. Only order-zero curvature is needed. -/
theorem complete_conjugate_laplacian_lower
    (g : ℝ → SmoothRiemannianMetric I M) {a b B₀ : ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hB₀ : 0 ≤ B₀)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B₀)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ))
    (hpos : ∀ s ∈ Ioc 0 (b - a), ∀ x, 0 < u s x)
    (hheat : ∀ s ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita (g (b - s))) (g (b - s)) (u s) x -
        metricScalarAt (g (b - s)) x * u s x) s)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 (b - a)) (x : M) :
    -(3 * (Module.finrank ℝ E : ℝ) ^ 2 * B₀ / 2 +
      8 * (Module.finrank ℝ E : ℝ) / τ) * u τ x ≤
        laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x := by
  let n : ℝ := Module.finrank ℝ E
  let K := n ^ 2 * B₀
  have hb := complete_perelman_trace_bound g hn hB₀ hflow hc hRm u hu hpos hheat hτ x
  have htrace : slicePerelmanTrace (g (b - τ)) (u τ) τ x ≤ 2 * K + 16 * n / τ := by
    have he : 2 * K + 16 * n / τ = (2 * K * τ + 16 * n) / τ := by
      field_simp [hτ.1.ne']
    rw [he]
    apply (le_div_iff₀ hτ.1).mpr
    dsimp only [K, n]
    nlinarith only [hb]
  have htime : b - τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hR : |metricScalarAt (g (b - τ)) x| ≤ K :=
    (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm (g (b - τ)) x).trans
      (mul_le_mul_of_nonneg_left (hRm (b - τ) htime x) (sq_nonneg _))
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hτ, mem_univ y⟩)
  have hd := density_laplacian_lower_of_trace_upper (g (b - τ)) hs (hpos τ hτ) hτ.1 x
    htrace (abs_le.mp hR).1
  have he : -((2 * K + 16 * n / τ) + K) / 2 = -(3 * K / 2 + 8 * n / τ) := by ring
  rw [he] at hd
  simpa only [K, n, mul_assoc] using hd

end RicciFlow.Analysis.Entropy
