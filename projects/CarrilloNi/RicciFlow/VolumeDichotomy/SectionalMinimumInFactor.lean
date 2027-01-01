/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalEvolution
import RicciFlow.VolumeDichotomy.SectionalCluster
import Mathlib.Basic.Real.Pointwise

/-! # Comparing the original cluster minimum with the local three-factor -/

noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology Pointwise Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

theorem minimumRayleighQuotient3_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    minimumRayleighQuotient3 (c • A) = c * minimumRayleighQuotient3 A := by
  let q := fun (B : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) =>
    ∑ i, x i * ∑ j, B i j * x j
  let K := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have h (x) : q (c • A) x = c * q A x := by
    simp [q, Finset.mul_sum, mul_assoc, mul_left_comm]
  change sInf (q (c • A) '' K) = c • sInf (q A '' K)
  rw [← Real.sInf_smul_of_nonneg hc]
  congr 1
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨q A x, ⟨x, hx, rfl⟩, (h x).symm⟩
  · rintro ⟨_, ⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,h x⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Only positive-scalar points need recentering. Continuity supplies the
whole backward neighborhood in the three-dimensional curvature-operator test.
The caller identifies limits of normalized matrices in the original cluster
set at such points and the particular minimizing value at the basepoint. -/
theorem nonnegative_of_realized_threeFactor_minimum
    {α β : ℝ} (h₀ : 0 ∈ Ioo α β)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.openInterval α β 0 h₀))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3) (x : M)
    (L : Set (Matrix (Fin 3) (Fin 3) ℝ)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hmin : ∀ A ∈ L, 2 * minimumRayleighQuotient3 D ≤ 2 * minimumRayleighQuotient3 A)
    (hunit : metricScalarAt (S.family.metric 0) x = 1)
    (htouch : leastCurvatureOperatorEigenvalueAt (S.family.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.family.metric 0) x) = minimumRayleighQuotient3 D)
    (hreal : ∀ t ∈ Ioo α β, ∀ y : M, 0 < metricScalarAt (S.family.metric t) y →
      ∃ B : Matrix (Fin 3) (Fin 3) ℝ, (metricScalarAt (S.family.metric t) y)⁻¹ • B ∈ L ∧
        minimumRayleighQuotient3 B = leastCurvatureOperatorEigenvalueAt (S.family.metric t) y
          (metricAlgebraicCurvatureTensorAt (S.family.metric t) y)) :
    0 ≤ 2 * minimumRayleighQuotient3 D := by
  let J := Ioo α β
  have ht : 0 ∈ (RealTimeInterval.openInterval α β 0 h₀).regular := h₀
  have hpos : 0 < S.scalar 0 x := by
    change 0 < metricScalarAt (S.family.metric 0) x
    rw [hunit]
    norm_num
  apply minimumRayleigh_ricciFlow_normalized_min_nonneg S hS hdim isOpen_Ioo
    (ordConnected_Ioo (a := α) (b := β)) h₀ (fun _ hy => hy) x (a := α) h₀.1 hpos
  · rw [htouch, hunit, mul_one]
  · have hp : ∀ᶠ p : ℝ × M in 𝓝 (0, x), 0 < S.scalar p.1 p.2 :=
      (hS.scalarCont.continuousAt (prod_mem_nhds
        ((RealTimeInterval.openInterval α β 0 h₀).regular_mem_nhds ht) univ_mem))
        |>.eventually_const_lt hpos
    have hj : ∀ᶠ p : ℝ × M in 𝓝 (0, x), p.1 ∈ J :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds h₀)
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds, hj.filter_mono nhdsWithin_le_nhds]
      with p hsp htp
    change 0 < metricScalarAt (S.family.metric p.1) p.2 at hsp
    obtain ⟨B, hB, he⟩ := hreal p.1 htp p.2 hsp
    have h := hmin _ hB
    rw [minimumRayleighQuotient3_smul_nonneg (inv_nonneg.mpr hsp.le), he] at h
    have hd := mul_le_mul_of_nonneg_right h hsp.le
    change _ ≤ 2 * _ at ⊢
    convert! hd using 1
    field_simp [show metricScalarAt (S.family.metric p.1) p.2 ≠ 0 from hsp.ne']

end RicciFlow.VolumeDichotomy
