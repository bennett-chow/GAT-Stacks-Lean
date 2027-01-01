import Continuation.DiracResidualTransport.TransportRecovery
import Continuation.DiracNormalPhase.All
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism

/-! Recovering the native radial transport equations without changing the coefficient family. -/

noncomputable section

open Bundle Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  (s : TangentSpinLift I M)

private abbrev consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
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

/-- The exact residuals of the same original Gaussian coefficients recover every
native radial transport equation, using only one positive time. -/
theorem spinor_transport_of_gaussian_residuals :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) {W : Set (M × M)}, IsOpen W →
      (∀ q ∈ W, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
    ∀ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ k, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, B k (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W}) →
      (∀ k q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
        F k q v = rawBundleConnLap s.metric s.spinConnection (fun y => B k (q.1, y) v) q.2 -
          s.spinCurvatureEndomorphism q.2 (B k q v)) →
    ∀ {t : ℝ}, 0 < t →
      (∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
        let P := bundleGaussianPolynomial 4
          (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
          (fun k y => B k (q.1, y) v) N
        deriv (fun u => P u q.2) t -
          (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
            s.spinCurvatureEndomorphism q.2 (P t q.2)) =
          (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
            Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
              t ^ N) • F N q v) →
      ∀ k q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
        s.spinConnection (fun y => B k (q.1, y) v) q.2
          (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
        ((k : ℝ) + (laplaceBeltrami I
          (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2) • B k q v =
          match k with | 0 => 0 | j + 1 => F j q v := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ W hW hn hi hphase B F hBsm hsource t ht hr k q hq v
  let _ := s.spinConnection_contMDiff
  have he : ContMDiffAt I 𝓘(ℝ) 2
      (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 := by
    have h := (hphase.contMDiffAt (hW.mem_nhds hq)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h.of_le (by simp)
  have hopen : IsOpen {z : TotalSpace S s.spinorCore.Fiber × M |
      (z.1.proj, z.2) ∈ W} := hW.preimage
    (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
      continuous_snd)
  have ha (j : ℕ) : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => (⟨y, B j (q.1, y) v⟩ : TotalSpace S s.spinorCore.Fiber)) q.2 := by
    have hp : ((⟨q.1, v⟩ : TotalSpace S s.spinorCore.Fiber), q.2) ∈
        {z : TotalSpace S s.spinorCore.Fiber × M | (z.1.proj, z.2) ∈ W} := hq
    exact (((hBsm j).contMDiffAt (hopen.mem_nhds hp)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by simp)
  have heik : inner ℝ
      (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2)
      (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) =
        2 * normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 := by
    rw [real_inner_self_eq_norm_sq]
    exact norm_mgradient_normalPhase_sq (hn q hq) (hi q hq)
  have htr := bundleGaussianPolynomial_transport_of_residuals s.metric s.spinConnection
    s.spinCurvatureEndomorphism 4 (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
    (fun j y => B j (q.1, y) v) he ha heik ht (fun N => ?_) k
  · cases k with
    | zero => exact htr
    | succ j => exact htr.trans (hsource j q hq v).symm
  · rw [← hsource N q hq v]
    exact hr N q hq v

end Smoothability.SpinSpinCCompatibility
