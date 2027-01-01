/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ShiftedRicciCutoffEnergy

/-! Shifted Ricci cutoff energy for the original function on its local smooth domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Actual shifted Ricci cutoff energy needs smoothness and harmonicity only
on an open neighborhood of a compact buffer containing the cutoff support.
The original function is unrestricted outside that neighborhood. -/
theorem integral_cutoff_shifted_ricci_le_of_contMDiffOn_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ} {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφK : tsupport φ ⊆ K)
    (hφ0 : ∀ x, 0 ≤ φ x)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0) (κ c : ℝ) :
    Integrable (fun x => φ x * (ricciTensor g x (gradFun g u x) (gradFun g u x) +
      κ * normGradSqFun g u x)) (riemannianVolumeMeasure I M g) ∧
    (∫ x, φ x * (ricciTensor g x (gradFun g u x) (gradFun g u x) +
      κ * normGradSqFun g u x) ∂riemannianVolumeMeasure I M g) ≤
      (1 / 2 : ℝ) * (∫ x, |ΔG g ⟨φ, hφ⟩ x| *
        |g.inner x (gradFun g u x) (gradFun g u x) - c|
          ∂riemannianVolumeMeasure I M g) +
      κ * (∫ x, φ x * g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hKV : K ⊆ V := fun x hx =>
    ⟨hKU hx, mem_interior_iff_mem_nhds.mpr (hFu x hx)⟩
  have hFV : ∀ x ∈ V, ΔG g ⟨F, hF⟩ x = 0 := by
    intro x hx
    have heq : F =ᶠ[𝓝 x] u := mem_interior_iff_mem_nhds.mp hx.2
    rw [← laplacian_levi_eq g hF x,
      laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
        (hu.contMDiffAt (hU.mem_nhds hx.1)) heq]
    exact hharm x hx.1
  have hgEq (x : M) (hx : x ∈ K) : gradFun g F x = gradFun g u x := by
    rw [gradFun_def, gradFun_def, (hFu x hx).mfderiv_eq]
    rfl
  have hzero (x : M) (hx : x ∉ K) : φ x = 0 ∧ ΔG g ⟨φ, hφ⟩ x = 0 := by
    have hxφ : x ∉ tsupport φ := fun hh => hx (hφK hh)
    refine ⟨image_eq_zero_of_notMem_tsupport hxφ, ?_⟩
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [Δ_g_congr_of_eventuallyEq g hφ contMDiff_const hev]
    exact Δ_g_const g 0 x
  have hQ : (fun x => φ x * (ricciTensor g x (gradFun g F x) (gradFun g F x) +
      κ * normGradSqFun g F x)) =
      (fun x => φ x * (ricciTensor g x (gradFun g u x) (gradFun g u x) +
        κ * normGradSqFun g u x)) := by
    funext x
    by_cases hx : x ∈ K
    · change φ x * (_ + κ * g.inner x (gradFun g F x) (gradFun g F x)) = _
      rw [hgEq x hx]
      rfl
    · simp only [(hzero x hx).1, zero_mul]
  have herror : (fun x => |ΔG g ⟨φ, hφ⟩ x| *
      |g.inner x (gradFun g F x) (gradFun g F x) - c|) =
      (fun x => |ΔG g ⟨φ, hφ⟩ x| *
        |g.inner x (gradFun g u x) (gradFun g u x) - c|) := by
    funext x
    by_cases hx : x ∈ K
    · rw [hgEq x hx]
    · simp only [(hzero x hx).2, abs_zero, zero_mul]
  have henergy : (fun x => φ x * g.inner x (gradFun g F x) (gradFun g F x)) =
      (fun x => φ x * g.inner x (gradFun g u x) (gradFun g u x)) := by
    funext x
    by_cases hx : x ∈ K
    · rw [hgEq x hx]
    · simp only [(hzero x hx).1, zero_mul]
  have hb := integral_cutoff_shifted_ricci_le_of_harmonic g hF hφ
    (hK.of_isClosed_subset (isClosed_tsupport φ) hφK) hφ0 hV (hφK.trans hKV) hFV
      (κ := κ) c
  rw [hQ, herror, henergy] at hb
  exact hb
end DifferentialGeometry
