/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes

/-!
# Actual metric support and inner vanishing for the two residual amplitudes

Exterior support is expressed using the extended metric distance. Finiteness is
used only inside the retained normal domain, so disconnected points cause no
false support conclusion through the totalized real conversion of infinity.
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
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual principal residual amplitude, before its Gaussian and gap power. -/
def normalPrincipalResidualAmplitude
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (q : ℝ × (M × M)) : ℝ :=
  normalCutoff g D ρ q * coefficientHeatOperator g Q (ψ N) q

/-- The principal amplitude has actual closed metric-ball support. -/
theorem normalPrincipalResidualAmplitude_eq_zero_of_notMem_closedBall
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))}
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (t : ℝ) (x y : M)
    (hy : y ∉ riemannianClosedBallOf (g t) x (2 * ρ)) :
    normalPrincipalResidualAmplitude g Q ψ D ρ N (t, y, x) = 0 := by
  have hd : ENNReal.ofReal (2 * ρ) < riemannianEDistOf (g t) y x := by
    rw [riemannianEDistOf_comm]
    exact lt_of_not_ge hy
  rw [normalPrincipalResidualAmplitude,
    normalCutoff_eq_zero_of_ofReal_lt g hfinite hρ hd, zero_mul]

/-- The actual annular polynomial has the same exterior metric-ball support. -/
theorem normalAnnularAmplitude_eq_zero_of_notMem_closedBall
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (V : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ContinuousOn (fun z : ℝ × (M × M) =>
      (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    (N : ℕ) (s t : ℝ) (x y : M) (hyV : (t, y) ∈ V)
    (hy : y ∉ riemannianClosedBallOf (g t) x (2 * ρ)) :
    normalAnnularAmplitude g ψ D ρ N s (t, y, x) = 0 := by
  apply (normalAnnularAmplitude_eventually_zero g ψ hD V hρ hS hzero N s hyV ?_).eq_of_nhds
  rintro ⟨hqD, _, hupper⟩
  have hd : ENNReal.ofReal (2 * ρ) < riemannianEDistOf (g t) y x := by
    rw [riemannianEDistOf_comm]
    exact lt_of_not_ge hy
  have hh := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hfinite _ hqD)).mp hd
  exact (not_lt_of_ge hupper) hh

/-- The inner normal ball gives actual vanishing of the annular amplitude;
the stronger joint zero germ is retained by the underlying theorem. -/
theorem normalAnnularAmplitude_eq_zero_of_distance_lt
    (g : ℝ → SmoothRiemannianMetric I M) (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (V : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ContinuousOn (fun z : ℝ × (M × M) =>
      (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (N : ℕ) (s : ℝ) (q : ℝ × (M × M)) (hqV : (q.1, q.2.1) ∈ V)
    (hq : (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal < ρ) :
    normalAnnularAmplitude g ψ D ρ N s q = 0 :=
  (normalAnnularAmplitude_eventually_zero g ψ hD V hρ hS hzero N s hqV
    (fun h => (not_le_of_gt hq) h.2.1)).eq_of_nhds

end HeatParametrix
