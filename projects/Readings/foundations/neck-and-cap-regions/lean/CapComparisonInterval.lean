/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.ClippedReciprocal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

/-! # A common continuation interval at each surviving cap mark

Only the high branch of the scalar derivative needs a bound. The example
is an actual homothetically shrinking round three-sphere of initial scalar one. -/

noncomputable section

open Bundle Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology NNReal

namespace RicciFlow.CapComparisonInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A high-branch derivative bound prevents a scalar mark from growing by
more than four-thirds on the stated physical time interval. -/
theorem clipped_mark {f : ℝ → ℝ} {a b h B : ℝ} (hab : a ≤ b)
    (hh : 0 < h) (hB : 0 < B) (η : ℝ≥0) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, B / h ^ 2 < f s → HasDerivAt f (deriv f s) s)
    (hhigh : ∀ s ∈ Ioo a b, B / h ^ 2 < f s → |deriv f s| ≤ η * f s ^ 2)
    (hstart : h ^ 2 * f a ≤ B) (hspan : 4 * η * B * (b - a) ≤ h ^ 2) :
    h ^ 2 * f b ≤ 4 * B / 3 := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  let q := B / h ^ 2
  have hq : 0 < q := div_pos hB hh2
  have hlip := lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
    (r := f) (r' := deriv f) (q := q) (C := η) hq hc hd hhigh
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hlip
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)
  have hqa : f a ≤ q := (le_div_iff₀ hh2).mpr (by simpa only [mul_comm] using hstart)
  rw [max_eq_left hqa, Real.dist_eq, Real.dist_eq, abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hdist
  have hlow := (abs_le.mp hdist).2
  have hscale : 4 * η * (b - a) ≤ q⁻¹ := by
    rw [show q⁻¹ = h ^ 2 / B by exact inv_div B (h ^ 2)]
    exact (le_div_iff₀ hB).mpr (by linarith only [hspan])
  have hrec : 3 / (4 * q) ≤ (max q (f b))⁻¹ := by
    rw [show (3 : ℝ) / (4 * q) = (3 / 4 : ℝ) * q⁻¹ by field_simp]
    linarith only [hlow, hscale]
  have hInv := inv_anti₀ (div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 4 * q)) hrec
  rw [inv_inv, inv_div] at hInv
  have hval := (le_max_right q (f b)).trans hInv
  calc
    h ^ 2 * f b ≤ h ^ 2 * (4 * q / 3) := mul_le_mul_of_nonneg_left hval hh2.le
    _ = 4 * B / 3 := by
      dsimp only [q]
      field_simp
-- End of clipped_mark

/-- A clipped reciprocal gives the same forward bound on every surviving
worldline, with only the high-curvature derivative estimate as input. The
time interval, the initial scalar and the conclusion are in physical units. -/
theorem surviving_scalar_bound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (x : M) {a b h B : ℝ} (hab : a ≤ b) (hh : 0 < h) (hB : 0 < B) (η : ℝ≥0)
    (hslab : Icc a b ⊆ D.carrier) (hstart : h ^ 2 * S.scalar a x ≤ B)
    (hhigh : ∀ s ∈ Ioo a b, B / h ^ 2 < S.scalar s x →
      |deriv (fun u => S.scalar u x) s| ≤ η * S.scalar s x ^ 2)
    (hspan : 4 * η * B * (b - a) ≤ h ^ 2) :
    h ^ 2 * S.scalar b x ≤ 4 * B / 3 := by
  have hdiff : DifferentiableOn ℝ (fun u : ℝ => S.scalar u x) (Icc a b) := by
    intro u hu
    exact hS.scalarTime (K := Icc a b) hu hslab x
  have hd (s : ℝ) (hs : s ∈ Ioo a b) (_ : B / h ^ 2 < S.scalar s x) :
      HasDerivAt (fun u => S.scalar u x) (deriv (fun u => S.scalar u x) s) s :=
    ((hdiff s ⟨hs.1.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  exact clipped_mark (f := fun s : ℝ => S.scalar s x) hab hh hB η
    hdiff.continuousOn hd hhigh hstart hspan
-- End of surviving_scalar_bound

/-- When a first cut has bounded scalar in the old cap scale, its strong neck
controls an earlier fixed slice and its central collar contains any specified
bounded path once the precision is chosen sufficiently small. -/
theorem earlier_neck_slice {r δ B L s a : ℝ} (hδ : 0 < δ)
    (hB : 0 < B) (hstart : a ≤ s) (hnear : s - a ≤ 1 / (4 * B))
    (hradius : 1 / 2 ≤ r ^ 2 * B) (hlength : 4 * δ * L < r) :
    s - r ^ 2 < a ∧ a ≤ s ∧ L < r / (4 * δ) := by
  have hr2 : 1 / (2 * B) ≤ r ^ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hhalf : 1 / (4 * B) < 1 / (2 * B) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  exact ⟨by linarith only [hr2, hnear, hhalf], hstart,
    (lt_div_iff₀ (by positivity)).mpr (by linarith)⟩
-- End of earlier_neck_slice

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Sphere3 := Metric.sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private def factor (t : ℝ) : ℝ := if t < 3 / 2 then 3 / 2 - t else 1

private theorem factor_pos (t : ℝ) : 0 < factor t := by
  unfold factor
  split_ifs with ht
  · linarith
  · exact zero_lt_one

/-- The smooth positive formula before the displayed spherical extinction time. -/
def picturedMetric (t : ℝ) : SmoothRiemannianMetric (𝓡 3) Sphere3 :=
  scaleMetric (factor t) (factor_pos t) roundThreeSphereShrinkerMetric

/-- Check the Ricci flow equation on every marked tangent pair of the
round family underlying the graph. The initial scalar is one. -/
theorem pictured_metric_evolves {t : ℝ} (ht : t < 3 / 2) (x : Sphere3)
    (v w : TangentSpace (𝓡 3) x) :
    HasDerivAt (fun s => (picturedMetric s).inner x v w)
      (-2 * ricciTensor (picturedMetric t) x v w) t := by
  have hr : ricciTensor roundThreeSphereShrinkerMetric x v w =
      (1 / 2 : ℝ) * roundThreeSphereShrinkerMetric.inner x v w := by
    exact roundSphereShrinkerMetric_ricciTensor (A := E4) (n := 3) (by decide) x v w
  rw [picturedMetric, ricciTensor_scaleMetric, hr]
  have hd := ((hasDerivAt_id t).const_sub (3 / 2 : ℝ)).mul_const
    (roundThreeSphereShrinkerMetric.inner x v w)
  have e : (fun s => (picturedMetric s).inner x v w) =ᶠ[𝓝 t]
      (fun s => (3 / 2 - s) * roundThreeSphereShrinkerMetric.inner x v w) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    change u < 3 / 2 at hu
    rw [picturedMetric, scaleMetric_inner, factor, ite_eq_left hu]
  convert hd.congr_of_eventuallyEq e using 1
  ring
-- End of pictured_metric_evolves

/-- The physical scalar curvature, including the two marked values and the
first doubling time of the worked constant-curvature example. -/
theorem round_first_doubling (x : Sphere3) :
    (∀ t : ℝ, t < 3 / 2 → metricScalarAt (picturedMetric t) x = (1 - 2 * t / 3)⁻¹) ∧
    metricScalarAt (picturedMetric (3 / 8)) x = 4 / 3 ∧
    (∀ t : ℝ, t < 3 / 2 → (2 ≤ metricScalarAt (picturedMetric t) x ↔ 3 / 4 ≤ t)) := by
  have hr (t : ℝ) (ht : t < 3 / 2) :
      metricScalarAt (picturedMetric t) x = (1 - 2 * t / 3)⁻¹ := by
    rw [picturedMetric, metricScalarAt_scaleMetric, roundThreeSphereShrinkerMetric_scalarCurvature,
      factor, ite_eq_left ht]
    field_simp
  refine ⟨hr, ?_, fun t ht => ?_⟩
  · rw [hr _ (by norm_num)]
    norm_num
  · rw [hr t ht, ← one_div, le_div_iff₀ (by linarith : 0 < 1 - 2 * t / 3)]
    constructor <;> intro h <;> linarith
-- End of round_first_doubling

end RicciFlow.CapComparisonInterval

end
