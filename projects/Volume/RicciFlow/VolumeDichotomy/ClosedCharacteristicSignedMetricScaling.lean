/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMaximalMetricScaling

/-! # Physical metric scaling for either sign of the elapsed characteristic time -/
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

/-- On either side of its starting time the actual suspended flow scales the metric
by the ratio of the two ages. Only the endpoint must belong to the maximal interval,
and the evolution and velocity laws are needed only between the two times. -/
theorem characteristic_maximal_signed_pullback_metric_eq
    (g : ℝ → SmoothRiemannianMetric I M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {a b s t A : ℝ} (hg : MetricFamilyLocallySmoothOn g a b)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (age : max s t < A)
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1)
    (velocity : ∀ q ∈ Ioo (min s t) (max s t), ∀ y, (Z (q, y)).2 = -(X q y))
    (metric : ∀ q ∈ Ioo (min s t) (max s t), ∀ (y : M) (u z : TangentSpace I y),
      HasDerivAt (fun r => (g r).inner y u z)
        (lieDerivMetric (g q) (X q) y u z - (g q).inner y u z / (A - q)) q)
    (x : M) (v w : TangentSpace I x)
    (survives : t - s ∈ maximalIntegralCurveInterval Z (s, x)) :
    let Φ (r : ℝ) (y : M) := (maximalIntegralCurve Z (s, y) (r - s)).2
    (g t).inner (Φ t x) (mfderiv I I (Φ t) x v) (mfderiv I I (Φ t) x w) =
      ((A - t) / (A - s)) * (g s).inner x v w := by
  intro Φ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have one := smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have zero := zero_mem_maximalIntegralCurveInterval (one (s,x))
  have alive (q : ℝ) (hq : q ∈ Icc (min s t) (max s t)) :
      q-s ∈ maximalIntegralCurveInterval Z (s,x) := by
    rcases le_total s t with st | ts
    · rw [min_eq_left st,max_eq_right st] at hq
      exact ordConnected_maximalIntegralCurveInterval.out zero survives
        ⟨sub_nonneg.mpr hq.1,sub_le_sub_right hq.2 s⟩
    · rw [min_eq_right ts,max_eq_left ts] at hq
      exact ordConnected_maximalIntegralCurveInterval.out survives zero
        ⟨sub_le_sub_right hq.1 s,sub_nonpos.mpr hq.2⟩
  have ratio := characteristic_local_pullback_metric_div_age_eq g X hg (lt_min hs.1 ht.1)
    min_le_max (max_lt hs.2 ht.2) age Φ x v w
    (fun q hq => characteristic_maximal_map_contMDiffAt Z smooth s q x (alive q hq))
    (fun q hq => characteristic_maximal_map_hasMFDerivAt_germ Z smooth clock s q x (X q)
      (velocity q hq) (alive q (Ioo_subset_Icc_self hq))) metric
  let H (r : ℝ) := (g r).inner (Φ r x) (mfderiv I I (Φ r) x v) (mfderiv I I (Φ r) x w) / (A-r)
  change H (min s t) = H (max s t) at ratio
  have same : H s = H t := by
    rcases le_total s t with st | ts
    · simpa only [min_eq_left st,max_eq_right st] using ratio
    · simpa only [min_eq_right ts,max_eq_left ts] using ratio.symm
  have initial : Φ s = id := by
    funext y
    simp only [Φ,sub_self,maximalIntegralCurve_zero
      (zero_mem_maximalIntegralCurveInterval (one (s,y))),id_eq]
  dsimp only [H] at same
  rw [initial] at same
  simp only [id_eq,mfderiv_id,ContinuousLinearMap.id_apply] at same
  have sa := sub_pos.mpr ((le_max_left s t).trans_lt age)
  have ta := sub_pos.mpr ((le_max_right s t).trans_lt age)
  have cross := (div_eq_div_iff sa.ne' ta.ne').mp same
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff sa.ne').mpr
  simpa only [mul_comm] using cross.symm

end RicciFlow.VolumeDichotomy
