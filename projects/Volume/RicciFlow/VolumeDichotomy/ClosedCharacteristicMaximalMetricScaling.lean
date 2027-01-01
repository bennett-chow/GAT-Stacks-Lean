/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalMetricGerms

/-! # Finite metric homothety along the literal maximal characteristic

The source pole is allowed any maximal existence interval containing both
physical endpoint times. The conclusion is pointwise on that survival domain.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]

/-- The actual maximal characteristic scales the metric by the ratio of physical
ages at every source point surviving to the target time. This includes the two
endpoint times and requires no complete spatial flow. -/
theorem characteristic_maximal_pullback_metric_eq
    (g : ℝ → SmoothRiemannianMetric I M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {a b s t A : ℝ} (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a < s) (hst : s ≤ t) (htb : t < b) (htA : t < A)
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1)
    (velocity : ∀ q ∈ Ioo s t, ∀ y, (Z (q, y)).2 = -(X q y))
    (metric : ∀ q ∈ Ioo s t, ∀ (y : M) (u z : TangentSpace I y),
      HasDerivAt (fun r => (g r).inner y u z)
        (lieDerivMetric (g q) (X q) y u z - (g q).inner y u z / (A - q)) q)
    (x : M) (v w : TangentSpace I x)
    (survives : t - s ∈ maximalIntegralCurveInterval Z (s, x)) :
    let Φ (r : ℝ) (y : M) := (maximalIntegralCurve Z (s, y) (r - s)).2
    (g t).inner (Φ t x) (mfderiv I I (Φ t) x v) (mfderiv I I (Φ t) x w) =
      ((A - t) / (A - s)) * (g s).inner x v w := by
  intro Φ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have survive (q : ℝ) (hq : q ∈ Icc s t) :
      q - s ∈ maximalIntegralCurveInterval Z (s, x) :=
    ordConnected_maximalIntegralCurveInterval.out
      (zero_mem_maximalIntegralCurveInterval (h1 (s, x))) survives
      ⟨sub_nonneg.mpr hq.1, sub_le_sub_right hq.2 s⟩
  have ratio := characteristic_local_pullback_metric_div_age_eq g X hg has hst htb htA
    Φ x v w (fun q hq => characteristic_maximal_map_contMDiffAt Z smooth s q x (survive q hq))
    (fun q hq => characteristic_maximal_map_hasMFDerivAt_germ Z smooth clock s q x (X q)
      (velocity q hq) (survive q (Ioo_subset_Icc_self hq))) metric
  have initial : Φ s = id := by
    funext y
    simp only [Φ, sub_self, maximalIntegralCurve_zero
      (zero_mem_maximalIntegralCurveInterval (h1 (s, y))), id_eq]
  dsimp only at ratio
  rw [initial] at ratio
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at ratio
  have hcross := (div_eq_div_iff
    (sub_pos.mpr (hst.trans_lt htA)).ne' (sub_pos.mpr htA).ne').mp ratio
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (sub_pos.mpr (hst.trans_lt htA)).ne').mpr
  simpa only [mul_comm] using hcross.symm

end RicciFlow.VolumeDichotomy
