import Continuation.DiracGlobalResidual.All
import Smoothability.LinearAlgebra.SpinorEnergyComparison

/-! The original order-six residual gives a bounded graph-forcing polynomial. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M}

private local instance consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
  [T2Space M] in
private theorem graph_forcing_energy_bound (y : M)
    (u v w : s.spinorCore.Fiber y) (A : ℝ) (hA : 0 ≤ A)
    (hu : (s.spinorHermitianFiber y u u).re ≤ A)
    (hv : (s.spinorHermitianFiber y v v).re ≤ A)
    (hw : (s.spinorHermitianFiber y w w).re ≤ A) :
    (s.spinorHermitianFiber y (u - (2 : ℝ) • v + w) (u - (2 : ℝ) • v + w)).re ≤ 64 * A := by
  have hnorm (z : s.spinorCore.Fiber y)
      (hz : (s.spinorHermitianFiber y z z).re ≤ A) : ‖z‖ ≤ Real.sqrt A := by
    apply Real.le_sqrt_of_sq_le
    exact (PositiveCliffordQuaternionic.norm_sq_le_spinorHermitian_self z).trans hz
  have h0 := hnorm u hu
  have h1 := hnorm v hv
  have h2 := hnorm w hw
  have hsum : ‖u - (2 : ℝ) • v + w‖ ≤ 4 * Real.sqrt A := by
    have htri := (norm_add_le (u - (2 : ℝ) • v) w).trans
      (add_le_add (norm_sub_le u ((2 : ℝ) • v)) le_rfl)
    have hsmul : ‖(2 : ℝ) • v‖ = 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsmul] at htri
    linarith
  have hsq : ‖u - (2 : ℝ) • v + w‖ ^ 2 ≤ 16 * A := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsum
    simpa only [mul_pow, Real.sq_sqrt hA, show (4 : ℝ) ^ 2 = 16 by norm_num] using h
  have he : (s.spinorHermitianFiber y (u - (2 : ℝ) • v + w)
      (u - (2 : ℝ) • v + w)).re ≤ 4 * ‖u - (2 : ℝ) • v + w‖ ^ 2 :=
    PositiveCliffordQuaternionic.spinorHermitian_self_le_four_norm_sq _
  linarith


private def nativeL (ψ : ∀ z : M, s.spinorCore.Fiber z) (z : M) :=
  rawBundleConnLap s.metric s.spinConnection ψ z - s.spinCurvatureEndomorphism z (ψ z)

private def residualSection (η : M → ℝ)
    (Q : ℝ → ∀ z : M, s.spinorCore.Fiber z) (t : ℝ) (z : M) :=
  deriv (fun u => η z • Q u z) t - nativeL (s := s) (fun z => η z • Q t z) z

private def residualEnergy (η : M → ℝ)
    (Q : ℝ → ∀ z : M, s.spinorCore.Fiber z) (t : ℝ) (y : M) (j : ℕ) : ℝ :=
  let w := ((nativeL (s := s))^[j]) (residualSection (s := s) η Q t) y
  (s.spinorHermitianFiber y w w).re

private def residualGraphEnergy (η : M → ℝ)
    (Q : ℝ → ∀ z : M, s.spinorCore.Fiber z) (t : ℝ) (y : M) : ℝ :=
  let R := residualSection (s := s) η Q t
  let L := nativeL (s := s)
  let w := R y - (2 : ℝ) • L R y + L (L R) y
  (s.spinorHermitianFiber y w w).re

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem residual_graph_energy_bound (η : M → ℝ)
    (Q : ℝ → ∀ z : M, s.spinorCore.Fiber z) (t : ℝ) (y : M) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ j ≤ 2, residualEnergy (s := s) η Q t y j ≤ A) :
    residualGraphEnergy (s := s) η Q t y ≤ 64 * A := by
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 le_rfl
  simp only [residualEnergy, Function.iterate_zero_apply] at h0
  simp only [residualEnergy, Function.iterate_one] at h1
  simp only [residualEnergy, Function.iterate_succ_apply', Function.iterate_zero_apply] at h2
  exact graph_forcing_energy_bound (s := s) y _ _ _ A hA h0 h1 h2


example (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        ∃ C ≥ 0, ∀ x y (v : s.spinorCore.Fiber x),
          (s.spinorHermitianFiber x v v).re ≤ 1 → ∀ t ∈ Ioc (0 : ℝ) 1,
            residualGraphEnergy (s := s) (fun z => η (x, z))
              (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                (fun k w => B k (x, w) v) 6) t y ≤ C := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hbound⟩ :=
    exists_spinor_gaussian_parametrix_with_global_residual_bound c
  obtain ⟨A, hA, hb⟩ := hbound 6 2 (by norm_num)
  refine ⟨ρ, hρ, η, hηone, B, hB0, 64 * A, mul_nonneg (by norm_num) hA, ?_⟩
  intro x y v hv t ht
  exact residual_graph_energy_bound (s := s) (fun z => η (x, z))
    (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
      (fun k w => B k (x, w) v) 6) t y A hA (by
        intro j hj
        simpa only [residualEnergy, residualSection, nativeL] using! hb x y v hv t ht j hj)

end Smoothability.SpinSpinCCompatibility
