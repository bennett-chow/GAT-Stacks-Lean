/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrix

/-!
# Actual metric support and cutoff coefficient regularity

The normal domain must contain only finite-distance pairs. This prevents the
extended-distance value infinity from becoming a spurious zero under toReal.
The actual cutoff coefficients extend smoothly by their proved zero germs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual normal cutoff vanishes beyond its outer metric radius. Finiteness
is required only on the normal domain, so disconnected manifolds are allowed. -/
theorem normalCutoff_eq_zero_of_ofReal_lt
    (g : ℝ → SmoothRiemannianMetric I M) {D : Set (ℝ × (M × M))}
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ × (M × M)}
    (hq : ENNReal.ofReal (2 * ρ) < riemannianEDistOf (g q.1) q.2.1 q.2.2) :
    normalCutoff g D ρ q = 0 := by
  by_cases hqD : q ∈ D
  · apply normalCutoff_eq_zero_of_two_mul_le_distance g hρ
    exact ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hfinite q hqD)).mp hq).le
  · exact normalCutoff_eq_zero_of_notMem g ρ hqD

/-- Viewed in the integrated earlier point, the actual finite parametrix is
supported in the later metric's closed ball about the output point. -/
theorem normalParametrix_eq_zero_of_notMem_closedBall
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))}
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (s t : ℝ) (x y : M)
    (hy : y ∉ riemannianClosedBallOf (g t) x (2 * ρ)) :
    normalParametrix g ψ D ρ N s (t, y, x) = 0 := by
  have hd : ENNReal.ofReal (2 * ρ) < riemannianEDistOf (g t) y x := by
    rw [riemannianEDistOf_comm]
    exact lt_of_not_ge hy
  rw [normalParametrix, normalCutoff_eq_zero_of_ofReal_lt g hfinite hρ hd, zero_mul]

/-- The actual cutoff times any interior smooth scalar is jointly smooth over
the base domain, using zero germs at exterior normal-domain points. -/
theorem contMDiffOn_normalCutoff_mul
    (g : ℝ → SmoothRiemannianMetric I M) {D : Set (ℝ × (M × M))}
    (hD : IsOpen D) (V : Set (ℝ × M)) (ρ : ℝ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q => normalCutoff g D ρ q * f q) {q | (q.1, q.2.1) ∈ V} := by
  have hin := (contMDiffOn_normalCutoff_interior g hD ρ hS).mul hf
  intro q hqV
  by_cases hqD : q ∈ D
  · exact (hin.contMDiffAt (hD.mem_nhds hqD)).contMDiffWithinAt
  · have hz : (fun z => normalCutoff g D ρ z * f z) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hzero q hqV hqD] with z hz
      change normalCutoff g D ρ z = 0 at hz
      rw [hz, zero_mul]
    exact (contMDiffAt_const.congr_of_eventuallyEq hz).contMDiffWithinAt

end HeatParametrix
