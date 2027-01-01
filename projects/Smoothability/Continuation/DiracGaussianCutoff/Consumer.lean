import Continuation.DiracGaussianCutoff.All
import Continuation.DiracResidualBounds.ScalarIteration

/-! Global original Gaussian columns retain the calibrated leading diagonal. -/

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

example (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ x (v : s.spinorCore.Fiber x) t, 0 < t →
          η (x, x) • bundleGaussianPolynomial 4
            (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
            (fun k y => B k (x, y) v) 0 t x = ((4 * Real.pi * t) ^ 2)⁻¹ • v) ∧
        ∀ x (v : s.spinorCore.Fiber x) N t j,
          let ψ := fun y => η (x, y) • bundleGaussianPolynomial 4
            (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) (fun k y => B k (x, y) v) N t y
          let L := fun φ y => rawBundleConnLap s.metric s.spinConnection φ y -
            s.spinCurvatureEndomorphism y (φ y)
          ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
            (fun y => TotalSpace.mk' S y (((L^[j]) ψ) y)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, he, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss⟩ :=
    exists_global_cutoff_spinor_gaussian_parametrix c
  refine ⟨ρ, hρ, η, B, hB0, ?_, ?_⟩
  · intro x v t ht
    have hηx : η (x, x) = 1 := hηone.self_of_nhdsSet (x, x) rfl
    have hexp : -(4 : ℝ) / 2 = -(2 : ℝ) := by norm_num
    simp only [hηx, one_smul, bundleGaussianPolynomial, normalPhase_self (hn x),
      neg_zero, zero_div, Real.exp_zero, mul_one, zero_add, Finset.sum_range_one,
      pow_zero, hB0, ContinuousLinearMap.id_apply, hexp,
      Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t), Real.rpow_two]
  · intro x v N t j
    dsimp only
    have hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, η (x, y) • bundleGaussianPolynomial 4
          (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
          (fun k z => B k (x, z) v) N t y⟩ : TotalSpace S s.spinorCore.Fiber)) :=
      (hgauss N t).comp
        ((contMDiff_const (c := (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk contMDiff_id)
    exact contMDiffOn_univ.mp
      (contMDiffOn_iterate_originalHeatOperator s isOpen_univ hψ.contMDiffOn j)

end Smoothability.SpinSpinCCompatibility
