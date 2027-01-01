import Continuation.DiracResidualL2.All
import Smoothability.Topology.TangentSpinorChiralNorms

/-! Both original chiral projections of the actual graph forcing satisfy the same L2 bound. -/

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

private abbrev consumerSpinorNorm (x : M) :
    NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) :
    NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] consumerSpinorRealSpace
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
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        ∃ C ≥ 0, ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∃ ψ : s.SmoothSpinorL2,
            (∀ y,
              let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                s.spinCurvatureEndomorphism z (σ z)
              let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                η (x, z) • bundleGaussianPolynomial 4
                  (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                  (fun k w => B k (x, w) v) 6 u z
              let R := fun z => deriv (fun u => Q u z) t - L (Q t) z
              s.toSpinorSection ψ y = R y - (2 : ℝ) • L R y + L (L R) y) ∧
            ‖s.spinorL2Embedding (s.smoothSpinorL2Positive ψ)‖ ≤ C ∧
            ‖s.spinorL2Embedding (s.smoothSpinorL2Negative ψ)‖ ≤ C := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint, hforcing, hbound⟩ :=
    exists_spinor_gaussian_parametrix_with_L2_graph_forcing_bound c
  obtain ⟨C, hC, hψ⟩ := hforcing 6 le_rfl
  refine ⟨ρ, hρ, η, hηone, B, hB0, C, hC, ?_⟩
  intro x v hv t ht
  obtain ⟨ψ, hval, hnorm⟩ := hψ x v hv t ht
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro y
    dsimp +instances only [bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hval ⊢
    convert (sameFun := false) hval y
  · rw [s.spinorL2Embedding.norm_map] at hnorm ⊢
    exact (s.norm_smoothSpinorL2_chiral_le ψ).1.trans hnorm
  · rw [s.spinorL2Embedding.norm_map] at hnorm ⊢
    exact (s.norm_smoothSpinorL2_chiral_le ψ).2.trans hnorm

end Smoothability.SpinSpinCCompatibility
