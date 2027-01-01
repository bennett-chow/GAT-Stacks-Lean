/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Two observers at a neckpinch

The waist uses the unit round orbit with the actual parabolic scale. The cap
estimate scales all covariant derivatives of the curvature of the given metrics.
The neckpinch existence, local cap estimates and identification of the smooth
cylindrical spacetime enter the geometric proof in the book. -/

noncomputable section

namespace RicciFlow.NeckpinchObservers

open Bundle Filter Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Tensor DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

abbrev RoundOrbit := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

noncomputable abbrev orbitMetric : SmoothRiemannianMetric (𝓡 2) RoundOrbit :=
  roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

/-- The reciprocal of the rescaled orbit radius squared gives the sectional
curvature of an actual round tangent plane at the specified rescaled time. -/
theorem waist_section_at_time (δ : ℕ → ℝ) (hδ : ∀ i, 0 < δ i)
    (hδlim : Tendsto δ atTop (𝓝 0)) (B : ℝ → ℝ) (hB : ∀ d > 0, 0 < B d)
    (hprofile : Tendsto (fun d => B d / d) (𝓝[>] 0) (𝓝 2))
    {u : ℝ} (hu : u < 1) (p : RoundOrbit) (v w : TangentSpace (𝓡 2) p)
    (hv : orbitMetric.inner p v v = 1) (hw : orbitMetric.inner p w w = 1)
    (hvw : orbitMetric.inner p v w = 0) :
    Tendsto (fun i => sectionalCurvature
      (scaleMetric (B (δ i * (1 - u)) / δ i)
        (div_pos (hB _ (mul_pos (hδ i) (sub_pos.mpr hu))) (hδ i)) orbitMetric) p v w)
      atTop (𝓝 (1 / (2 * (1 - u)))) := by
  have htime : Tendsto (fun i => δ i * (1 - u)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using hδlim.mul_const (1 - u),
      .of_forall fun i => mul_pos (hδ i) (sub_pos.mpr hu)⟩
  have hratio : Tendsto (fun i => B (δ i * (1 - u)) / δ i) atTop (𝓝 (2 * (1 - u))) := by
    refine ((hprofile.comp htime).mul_const (1 - u)).congr' (.of_forall fun i => ?_)
    dsimp only [Function.comp_apply]
    field_simp [ne_of_gt (hδ i), ne_of_gt (sub_pos.mpr hu)]
  have hround : sectionalCurvature orbitMetric p v w = 1 := by
    rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal orbitMetric p v w hv hw hvw]
    rw [roundMetric_sec_value]
    simp only [hv, hw, hvw, mul_one, zero_mul, sub_zero]
  convert hratio.inv₀ (ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr hu))) using 1
  · funext i
    rw [sectionalCurvature_scaleMetric, hround, mul_one]
  · rw [one_div]
-- End of waist_section_at_time

section Cap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompleteSpace E]

/-- The intrinsic length of the kth covariant derivative of the curvature tensor. -/
noncomputable def curvatureJetNorm (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x))

/-- On a cap window with a uniform bound for a curvature derivative, the
actual rescaled derivative tends uniformly to zero, even for moving points. -/
theorem cap_curvature_jets_vanish {A : Type*} (W : Set A) (k : ℕ)
    (g : ℕ → A → SmoothRiemannianMetric I M) (x : ℕ → A → M)
    (L : ℕ → ℝ) (hL : ∀ i, 0 < L i) (hLinf : Tendsto L atTop atTop)
    {C : ℝ} (hcap : ∀ᶠ i in atTop, ∀ z ∈ W, curvatureJetNorm (g i z) k (x i z) ≤ C) :
    TendstoUniformlyOn (fun i z => curvatureJetNorm
      (scaleMetric (L i ^ 2) (sq_pos_of_pos (hL i)) (g i z)) k (x i z))
      (fun _ => 0) atTop W := by
  have hfactor : Tendsto (fun i => ((L i)⁻¹) ^ (2 + k) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hLinf).pow (2 + k)).mul_const C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hcap, hfactor.eventually_lt_const hε] with i hci hi z hz
  rw [Real.dist_eq, zero_sub, abs_neg]
  unfold curvatureJetNorm
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq (g i z) (L i) (hL i)]
  exact (mul_le_mul_of_nonneg_left (hci z hz)
    (pow_nonneg (inv_nonneg.mpr (hL i).le) _)).trans_lt hi
-- End of cap_curvature_jets_vanish

end Cap

end RicciFlow.NeckpinchObservers
