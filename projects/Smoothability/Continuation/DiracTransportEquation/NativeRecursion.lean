import Continuation.DiracHigherAmplitude.Recursion
import Continuation.DiracTransportEquation.NativeEquation
import Continuation.DiracLocalOperator.NativeSource
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-! One smooth sequence satisfies every original higher heat transport equation. -/

noncomputable section

open Bundle MeasureTheory Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

private local instance sequenceSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance sequenceSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance sequenceSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance sequenceSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance sequenceSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance sequenceSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance sequenceSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance sequenceSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- One sequence obeys the literal radial recurrence and every original heat transport equation. -/
theorem exists_smooth_spinor_heat_transport :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) (U : Set (M × M))
      (χ : M → OpenPartialHomeomorph (M × E4) (M × M)),
      (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) →
      (∀ a, (χ a).target = U ∩ ((c.cover a : Set M) ×ˢ univ)) →
      (∀ a p, χ a p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) →
      (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) →
      (∀ q ∈ U, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∀ {W : Set (M × M)}, IsOpen W → W ⊆ U →
      (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
        (q.1, riemannianExp I M q.1
          (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) →
      ∀ A₀ : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ x, (x, x) ∈ W → A₀ (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, A₀ (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} →
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : M × TotalSpace S s.spinorCore.Fiber =>
          (⟨z.1, (A₀ (z.1, z.2.proj)).inverse z.2.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1, z.2.proj) ∈ W} →
      (∀ q ∈ W, (A₀ q).IsInvertible) →
      (∀ q ∈ W, ∀ a : s.spinorCore.Fiber q.1,
        s.spinConnection (fun z => A₀ (q.1, z) a) q.2
          (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
            ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2) •
              A₀ q a = 0) →
      ∃ A F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        A 0 = A₀ ∧
        (∀ n q, A (n + 1) q = spinorRadialTransportIntegral s ρ n A₀ (F n) q) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => A n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (A n q v)) ∧
        (∀ n q, q ∉ W → F n q = 0) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, A n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n x, (x, x) ∈ W → A (n + 1) (x, x) = ((n + 1 : ℕ) : ℝ)⁻¹ • F n (x, x)) ∧
        ∀ n q, q ∈ W → ∀ a : s.spinorCore.Fiber q.1,
          s.spinConnection (fun z => A (n + 1) (q.1, z) a) q.2
            (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
              (((laplaceBeltrami I
                (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2) +
                (n + 1 : ℝ)) • A (n + 1) q a =
                  rawBundleConnLap s.metric s.spinConnection (fun z => A n (q.1, z) a) q.2 -
                    s.spinCurvatureEndomorphism q.2 (A n q a) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ U χ hs ht hf hχ hχi hn W hW hWU hstar A₀ hdiag hA hAi hInv hlead
  obtain ⟨B, F, hB0, hrec, hsource, hzero, hBsm, hFsm, hBdiag⟩ :=
    exists_smooth_spinor_radial_heat_recursion c ρ U χ hs ht hf hχ hχi hn
      hW hWU hstar A₀ hdiag hA hAi
  refine ⟨B, F, hB0, hrec, hsource, hzero, hBsm, hFsm, hBdiag, ?_⟩
  intro n q hq a
  have hnext : B (n + 1) = spinorRadialTransportIntegral s ρ n A₀ (F n) := funext (hrec n)
  rw [hnext]
  exact (spinorRadialTransportIntegral_transport_equation s c ρ U χ hs ht hf hχ hχi hn
    hW hWU hstar n A₀ (F n) hA hAi (hFsm n) hInv
      (fun q => (laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2)
        hlead q hq a).trans (hsource n q hq a)

end Smoothability.SpinSpinCCompatibility
