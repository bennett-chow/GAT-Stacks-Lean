/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.RegularityContract
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! The positive-time entropy buffer contains the actual neck observation region. -/

noncomputable section
open Manifold Metric Set MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- The measurable positive-time extension equals the actual entropy on
`(0,2] × B2` whenever the cutoff parameter is at most one quarter. -/
theorem LocalEntropySetup.bufferedEntropy_eq_on_neck_buffer
    (A : LocalEntropySetup g p δ Ccut) (n : ℕ) (Cerror : ℝ)
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ x ∈ ball p 2,
      A.bufferedEntropy n Cerror (δ⁻¹ / 2) ((δ⁻¹) ^ 2) t x = A.entropy n Cerror t x := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  intro t ht ht2 x hx
  have hinv : 4 ≤ δ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hδ).mpr
    linarith
  have htime : t ∈ Ioc (0 : ℝ) ((δ⁻¹) ^ 2) := ⟨ht, by nlinarith only [hinv, ht2]⟩
  have hspace : x ∈ riemannianBallOf g p (δ⁻¹ / 2) := by
    have he (y z : M) : edist y z = riemannianEDistOf g y z := rfl
    change riemannianEDistOf g p x < ENNReal.ofReal (δ⁻¹ / 2)
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact hx.trans_le (by linarith)
  exact A.bufferedEntropy_eq n Cerror _ _ htime hspace

end CheegerJiangNaber
