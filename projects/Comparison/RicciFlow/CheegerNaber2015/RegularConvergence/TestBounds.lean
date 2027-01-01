/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.ChartJets

/-! Uniform intrinsic bounds for both derivatives of a transported smooth test function. -/
noncomputable section
open Manifold Set Filter Function Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
open Tensor0SBundle PoissonHessian
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r m L : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}
local notation "E" => Coordinates n
local notation "Ib" => ModelIndex n

omit [T2Space M] [SigmaCompactSpace M] in
/-- Off the closed support, both intrinsic derivatives of a scalar vanish. -/
theorem zero_jets_outside_tsupport {f : M → ℝ} {y : M} (hy : y ∉ tsupport f) :
    normGradSqFun g f y = 0 ∧ normSq0S g y 2 (hessTensorAt g f y) = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hy
  refine ⟨normGradSqFun_eq_zero_iff.mpr ?_, ?_⟩
  · rw [he.mfderiv_eq, show mfderiv (𝓡 n) 𝓘(ℝ) (0 : M → ℝ) y = 0 from mfderiv_const]
    simp
  have hzero : hessFun g (0 : M → ℝ) y = 0 := by
    simpa using congrFun (hessFun_smul g 0 (fun _ : M => (1 : ℝ))) y
  have ht : hessTensorAt g f y = 0 := by
    ext v
    have hv : v = vec2 (I := 𝓡 n) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    rw [hv, hessTensorAt_apply, hessFun_congr g he, hzero]
    rfl
  rw [ht]
  exact ((tensor0SMetricData g y 2).inner_self_eq_zero_iff 0).2 rfl

/-- The same two bounds work for every original manifold and chart with these constants. -/
theorem IsEllipticChart.transplant_jet_bounds (h : IsEllipticChart g m L o r φ)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {K : Set E} (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r) (hs : support u ⊆ K) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : ∀ z ∈ K, ‖fderiv ℝ u z‖ ≤ A)
    (hDD : ∀ z ∈ K, ∑ i : Ib, ∑ j : Ib, |secondEntry u i j z| ≤ B) (y : M) :
    let f := transplant φ r u
    Real.sqrt (normGradSqFun g f y) ≤ A / m ∧
      Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ≤ (n : ℝ)^2 * coordinateInverseBound n m *
        (B + chartHessianDrift n m r * A) := by
  obtain ⟨hf, ht⟩ := h.chart.transplant_smooth_compact hu hK hKr hs
  have hm := h.ellipticity.lower_pos
  have hC := coordinateInverseBound_nonneg n m
  have hDr := chartHessianDrift_nonneg n m h.chart.radius_pos
  dsimp only
  by_cases hy : y ∈ tsupport (transplant φ r u)
  · obtain ⟨z, hz, rfl⟩ := ht hy
    let z' : coordinateBall n r := ⟨z, hKr hz⟩
    have he := (h.chart.transplant_comp u).eventuallyEq_of_mem (isOpen_ball.mem_nhds (hKr hz))
    have he' : fderiv ℝ (transplant φ r u ∘ φ) =ᶠ[𝓝 z] fderiv ℝ u :=
      he.eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq
    refine ⟨(h.sqrt_normGradSq_le_chart hf z').trans ?_,
      (intrinsic_hessian_le_coordinate_sum h hf.contMDiffOn z').trans ?_⟩
    · change ‖fderiv ℝ (transplant φ r u ∘ φ) z‖ / m ≤ _
      rw [he.fderiv_eq]
      gcongr
      exact hD z hz
    · have hentries (i j : Ib) : secondEntry (transplant φ r u ∘ φ) i j z =
            secondEntry u i j z := by unfold secondEntry; rw [he'.fderiv_eq]
      simp only [show z'.val = z from rfl, he.fderiv_eq, hentries]
      gcongr
      · exact hDD z hz
      · exact hD z hz
  · obtain ⟨hg, hh⟩ := zero_jets_outside_tsupport (g := g) hy
    rw [hg, hh, Real.sqrt_zero]
    exact ⟨div_nonneg hA hm.le, by positivity⟩

end DifferentialGeometry.HarmonicRadius
