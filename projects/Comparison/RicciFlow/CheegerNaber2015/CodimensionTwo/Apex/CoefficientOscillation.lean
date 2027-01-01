import RicciFlow.CheegerNaber2015.HarmonicRadius.Ellipticity
import DifferentialGeometry.Geometry.Metric.SourceTangentSmooth
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.MeanValue

/-! The derivative part of (2.10) bounds actual variation of the pulled-back metric. -/

noncomputable section
open Manifold Bundle Set Metric
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {φ : OpenPartialHomeomorph (Coordinates n) M} {x : M} {r : ℝ}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem IsChart.contDiffOn_coefficient (h : IsChart g x r φ) (i j : Fin n) :
    ContDiffOn ℝ ∞ (coefficient g φ i j) (ball 0 r) := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Coordinates n) (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hs (a : Fin n) := Geometry.contMDiffOn_source_partial isOpen_ball h.smooth
    (m := ∞) le_rfl (EuclideanSpace.single a (1 : ℝ))
  exact contMDiffOn_iff_contDiffOn.mp ((hs i).inner_bundle (hs j))

theorem IsChart.partial_coefficient_le (h : IsChart g x r φ) {z : Coordinates n}
    (hz : z ∈ ball 0 r) (i j k : Fin n) :
    |fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)| ≤ (1 / 1000) / r := by
  let D := fun w => fderiv ℝ (coefficient g φ i j) w (EuclideanSpace.single k 1)
  have hp : ENNReal.ofReal |D z| ≤ uniformNormOn (ball 0 r) D :=
    le_iSup_of_le ⟨z, hz⟩ le_rfl
  have hd : ENNReal.ofReal r * ENNReal.ofReal |D z| ≤ ENNReal.ofReal (1 / 1000) := by
    refine (mul_le_mul' le_rfl hp).trans ?_
    exact (le_add_left le_rfl).trans (h.metric_bound i j k)
  rw [← ENNReal.ofReal_mul h.radius_pos.le,
    ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (1 / 1000 : ℝ))] at hd
  exact (le_div_iff₀ h.radius_pos).mpr (by simpa only [mul_comm, D] using hd)

private theorem opNorm_le_of_coordinate_bound (T : Coordinates n →L[ℝ] ℝ) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ i : Fin n, |T (EuclideanSpace.single i 1)| ≤ A) : ‖T‖ ≤ n * A := by
  apply T.opNorm_le_bound (by positivity)
  intro v
  have hsum : v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
    ext j
    simp [Pi.single_apply, mul_ite]
  calc
    ‖T v‖ = ‖∑ i : Fin n, v i • T (EuclideanSpace.single i 1)‖ := by
      nth_rw 1 [hsum]
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ i : Fin n, ‖v‖ * A := (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

/-- Each coefficient varies at most linearly with the coordinate displacement,
with the inverse-radius coefficient coming from the derivative supremum in (2.10). -/
theorem IsChart.abs_coefficient_sub_le (h : IsChart g x r φ) (i j : Fin n)
    {z w : Coordinates n} (hz : z ∈ ball 0 r) (hw : w ∈ ball 0 r) :
    |coefficient g φ i j z - coefficient g φ i j w| ≤
      (n * ((1 / 1000) / r)) * ‖z - w‖ := by
  have hd := (h.contDiffOn_coefficient i j).differentiableOn (by simp)
  exact (convex_ball (0 : Coordinates n) r).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (hd v hv).differentiableAt (isOpen_ball.mem_nhds hv))
    (fun v hv => opNorm_le_of_coordinate_bound _
      (div_nonneg (by norm_num) h.radius_pos.le) (h.partial_coefficient_le hv i j)) hw hz

end DifferentialGeometry.HarmonicRadius
