/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.StaticSemigroupInitial
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ScalarPath

/-!
# Joint smoothness up to the initial time of the static heat flow of smooth data

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7,
static case. For smooth initial data `φ` on a compact boundaryless manifold, the static heat
evolution `(r, x) ↦ ∫ φ dν_{x, s + r; s}` is jointly smooth on `[0, T] × M`, including the initial
time.

The proof is spectral. The evolution is `Σ_i e^{-λ_i r} d_i e_i(x)`, where `d_i` are the
eigen-coefficients of `φ`. DifferentialGeometry's `scalar_path_recon` turns Sobolev-weighted
bounds on the time coefficients into `C^N` regularity of such series on `[a, b] × M`. Its proof
uses the polynomial jet bounds `scalar_jet_uniform` for eigenfunctions in charts. The required
bounds here are
`(1 + λ)^m (∂_r^j (e^{-λ r} d))² ≤ (1 + λ)^{m + 2j} d²` for `r ≥ 0`, and the right side is
summable because smooth data lie in every Sobolev space (`ccTensorToHs`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- The Sobolev-weighted bound on the time derivatives of a heat coefficient at nonnegative
times: `(1 + λ)^m (∂_r^j (e^{-λ r} d))² ≤ (1 + λ)^{m + 2j} d²`. -/
theorem tensorSobolevWeight_mul_iteratedDeriv_scalarHeatCoeff_sq_le
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g) (i : TensorEigenIdx00 g)
    {t : ℝ} (ht : 0 ≤ t) (j m : ℕ) :
    tensorSobolevWeight i (m : ℝ) *
        (iteratedDeriv j (fun s => scalarHeatCoeff g u₀ i s) t) ^ 2 ≤
      tensorSobolevWeight i ((m + 2 * j : ℕ) : ℝ) *
        (tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 0) u₀ i) ^ 2 := by
  rw [scalarHeatCoeff_iteratedDeriv]
  set lam := TensorEigenIdx.lambda (I := I) (M := M) i
  set d := tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 0) u₀ i
  have hlam : 0 ≤ lam := tensor_lambda_nonneg (I := I) (M := M) i
  have hbase : 0 ≤ 1 + lam := by linarith
  have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp0 : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have hcoeff : scalarHeatCoeff g u₀ i t = Real.exp (-lam * t) * d := rfl
  rw [hcoeff]
  simp only [tensorSobolevWeight, Real.rpow_natCast]
  have hpow : ((-lam) ^ j) ^ 2 ≤ (1 + lam) ^ (2 * j) := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, neg_sq, ← pow_mul]
    exact pow_le_pow_left₀ hlam (by linarith) _
  have he2 : Real.exp (-lam * t) ^ 2 ≤ 1 := by nlinarith
  calc (1 + lam) ^ m * ((-lam) ^ j * (Real.exp (-lam * t) * d)) ^ 2
      = (1 + lam) ^ m * (((-lam) ^ j) ^ 2 * Real.exp (-lam * t) ^ 2 * d ^ 2) := by ring
    _ ≤ (1 + lam) ^ m * ((1 + lam) ^ (2 * j) * 1 * d ^ 2) := by
        gcongr
    _ = (1 + lam) ^ (m + 2 * j) * d ^ 2 := by ring

/-- **Joint smoothness up to the initial time** of the spectral heat flow of smooth data. -/
theorem contMDiffOn_scalarHeatFlowTensor_smoothInitial (g : SmoothRiemannianMetric I M)
    (u₀ : SmoothScalar g) {T : ℝ} (hT : 0 < T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) q.1 q.2)
      (Icc 0 T ×ˢ univ) := by
  rw [contMDiffOn_infty]
  intro N
  refine scalar_path_recon g (scalar_eigen_tail g) hT N
    (fun i s => scalarHeatCoeff g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s)
    isOpen_univ (subset_univ _)
    (fun i => (scalarHeatCoeff_contDiff g _ i N).contDiffOn) ?_
  intro j _ m
  refine ⟨fun i => tensorSobolevWeight i ((m + 2 * j : ℕ) : ℝ) *
      (tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 0)
        (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i) ^ 2,
    (ccTensorToHs g 0 ((m + 2 * j : ℕ) : ℝ) (scalarCcLift g u₀)).weighted_summable, ?_⟩
  intro i t ht
  exact tensorSobolevWeight_mul_iteratedDeriv_scalarHeatCoeff_sq_le g _ i ht.1 j m

/-- The static heat evolution of smooth data is the spectral heat flow at all nonnegative
times. -/
theorem integral_staticHeatKernel_eq_scalarHeatFlowTensor (g : SmoothRiemannianMetric I M)
    (s : ℝ) (φ : SmoothScalar g) {r : ℝ} (hr : 0 ≤ r) (x : M) :
    ∫ y, φ.toFun y ∂staticHeatKernel g s (s + r) x =
      scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g φ)) r x := by
  have := borelSpace_borelOf M
  rcases hr.eq_or_lt with h0 | hpos
  · rw [← h0, add_zero, staticHeatKernel_self, Kernel.id_apply, integral_dirac,
      scalarHeatFlowTensor_zero_apply]
  · rw [integral_staticHeatKernel_eq_scalarHeatFlow g (by linarith) φ.smooth.continuous,
      add_sub_cancel_left, scalarHeatFlow, tensor00ScalarL2Equiv_symm_continuousToL2]

/-- **Joint smoothness up to the initial time.** For smooth `φ`, the static heat evolution
`(r, x) ↦ ∫ φ dν_{x, s + r; s}` is smooth on `[0, T] × M`. -/
theorem contMDiffOn_integral_staticHeatKernel_Icc (g : SmoothRiemannianMetric I M) (s : ℝ)
    (φ : SmoothScalar g) {T : ℝ} (hT : 0 < T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∫ y, φ.toFun y ∂staticHeatKernel g s (s + p.1) p.2)
      (Icc 0 T ×ˢ univ) :=
  (contMDiffOn_scalarHeatFlowTensor_smoothInitial g φ hT).congr fun p hp =>
    integral_staticHeatKernel_eq_scalarHeatFlowTensor g s φ hp.1.1 p.2

end RicciFlow.Analysis.Heat.SmoothKernel

end
