import Continuation.DiracGaussianResidual.Residual
import Continuation.DiracLeadingAmplitude.All
import Continuation.DiracTransportEquation.All
import Continuation.DiracRadialDensity.ActualRadial

/-! One original geometric coefficient family has the exact finite Gaussian residual. -/

noncomputable section

open Bundle Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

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

/-- The original normal charts and spin connection produce one smooth amplitude family,
with its literal radial recurrence and the exact residual in every finite order. -/
theorem exists_smooth_spinor_gaussian_parametrix :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      ∃ χ : M → OpenPartialHomeomorph (M × E4) (M × M),
        (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) ∧
        (∀ a, (χ a).target = (U : Set (M × M)) ∩ ((c.cover a : Set M) ×ˢ univ)) ∧
        (∀ a p, χ a p = (p.1, riemannianExp I M p.1
          (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) ∧
        (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
        (∀ x : M, riemannianExp I M x '' Metric.ball 0 (8 * ρ) = {y | (x, y) ∈ U}) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) U ∧
        ∃ J : M × M → ℝ,
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ J U ∧ (∀ q ∈ U, 0 < J q) ∧
          (∀ x, J (x, x) = 1) ∧
          (∀ a q, q ∈ (χ a).target → J q = framedExponentialDensity c a ((χ a).symm q)) ∧
          ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧ W ⊆ U ∧
            (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
              (q.1, riemannianExp I M q.1
                (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) ∧
            ∃ R : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
              (∀ x, R (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
              (∀ q ∈ W, (R q).IsInvertible) ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                R q (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨q.1, v⟩)).2 =
                  (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨q.2, R q v⟩)).2) ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                R q (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨q.1, v⟩)).2 =
                  (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨q.2, R q v⟩)).2) ∧
              let A := fun q => (Real.sqrt (J q))⁻¹ • R q
              (∀ x, A (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
              (∀ q ∈ W, (A q).IsInvertible) ∧
              ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
                  (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                    {z | (z.1.proj, z.2) ∈ W} ∧
              ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
                  (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ :
                    Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ W} ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                s.spinConnection (fun y => A (q.1, y) v) q.2
                    (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
                  ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
                    q.2 - 4) / 2) • A q v = 0) ∧
              ∃ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
                B 0 = A ∧
                (∀ n q, B (n + 1) q = spinorRadialTransportIntegral s ρ n A (F n) q) ∧
                (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
                  F n q v =
                    rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
                    s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
                (∀ n q, q ∉ W → F n q = 0) ∧
                (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
                  (fun z : TotalSpace S s.spinorCore.Fiber × M =>
                    (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
                      {z | (z.1.proj, z.2) ∈ W}) ∧
                (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
                  (fun z : TotalSpace S s.spinorCore.Fiber × M =>
                    (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
                      {z | (z.1.proj, z.2) ∈ W}) ∧
                (∀ n x, (x, x) ∈ W → B (n + 1) (x, x) = ((n + 1 : ℕ) : ℝ)⁻¹ • F n (x, x)) ∧
                (∀ n q, q ∈ W → ∀ a : s.spinorCore.Fiber q.1,
                  s.spinConnection (fun z => B (n + 1) (q.1, z) a) q.2
                    (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
                      (((laplaceBeltrami I
                        (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2) +
                          (n + 1 : ℝ)) • B (n + 1) q a =
                            rawBundleConnLap s.metric s.spinConnection
                              (fun z => B n (q.1, z) a) q.2 -
                                s.spinCurvatureEndomorphism q.2 (B n q a)) ∧
                ∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
                  let P := bundleGaussianPolynomial 4
                    (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
                    (fun k y => B k (q.1, y) v) N
                  deriv (fun r => P r q.2) t -
                    (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
                      s.spinCurvatureEndomorphism q.2 (P t q.2)) =
                    (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
                      Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 /
                        (2 * t))) * t ^ N) • F N q v := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, -, hn, hi, hphase, -, -, hcharts⟩ :=
    exists_normal_density_phase_volume_radial_charts c
  choose χ hs ht hf hχ hχi hmargin hb hcenter hdom hpos hJ hJ0 hvol hrad htime using hcharts
  obtain ⟨J, hJsm, hJpos, hJdiag, hJchart, W, hW, hdiag, hWU, hstable,
      R, hRdiag, hRinv, hRplus, hRminus, hAdiag, hAinv, hAact, hAiact, hApde⟩ :=
    exists_normalized_radial_spinor_amplitude c hρ U χ hs ht hf hχ hχi (fun q _ => hn q.1)
  obtain ⟨B, F, hB0, hrec, hsource, hzero, hBsm, hFsm, hBdiag, hBtransport⟩ :=
    exists_smooth_spinor_heat_transport c ρ U χ hs ht hf hχ hχi
      (fun q _ => hn q.1) hW hWU hstable
        (fun q => (Real.sqrt (J q))⁻¹ • R q) (fun x _ => hAdiag x) hAact hAiact hAinv hApde
  refine ⟨ρ, hρ, U, χ, hs, ht, hf, hn, hi, hphase,
    J, hJsm, hJpos, hJdiag, hJchart, W, hW, hdiag, hWU, hstable,
    R, hRdiag, hRinv, hRplus, hRminus, hAdiag, hAinv, hAact, hAiact, hApde,
    B, F, hB0, hrec, hsource, hzero, hBsm, hFsm, hBdiag, hBtransport, ?_⟩
  intro N q hq v t htpos
  dsimp only
  let _ := s.spinConnection_contMDiff
  have he : ContMDiffAt I 𝓘(ℝ) 2
      (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 := by
    have h := (hphase.contMDiffAt (U.isOpen.mem_nhds (hWU hq))).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h.of_le (by simp)
  have hopen : IsOpen {z : TotalSpace S s.spinorCore.Fiber × M |
      (z.1.proj, z.2) ∈ W} := hW.preimage
    (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
      continuous_snd)
  have ha (k : ℕ) : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => (⟨y, B k (q.1, y) v⟩ : TotalSpace S s.spinorCore.Fiber)) q.2 := by
    have hp : ((⟨q.1, v⟩ : TotalSpace S s.spinorCore.Fiber), q.2) ∈
        {z : TotalSpace S s.spinorCore.Fiber × M | (z.1.proj, z.2) ∈ W} := hq
    have h := ((hBsm k).contMDiffAt (hopen.mem_nhds hp)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h.of_le (by simp)
  have heik : inner ℝ
      (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2)
      (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) =
        2 * normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 := by
    rw [real_inner_self_eq_norm_sq]
    exact norm_mgradient_normalPhase_sq (hn q.1) ((hi q.1).symm ▸ hWU hq)
  have hres := bundleGaussianPolynomial_residual_of_transport s.metric s.spinConnection
    s.spinCurvatureEndomorphism 4 (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
    (fun k y => B k (q.1, y) v) N he (fun k _ => ha k) heik
    (fun k _ => ?_) htpos
  · rw [← hsource N q hq v] at hres
    exact hres
  · cases k with
    | zero => simpa only [Nat.cast_zero, zero_add, hB0] using hApde q hq v
    | succ k =>
      simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hBtransport k q hq v

end Smoothability.SpinSpinCCompatibility
