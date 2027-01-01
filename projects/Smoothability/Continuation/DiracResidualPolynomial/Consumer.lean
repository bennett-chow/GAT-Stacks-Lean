import Continuation.DiracResidualPolynomial.All
import Continuation.DiracGaussianCutoff.NativeFamily

/-! The actual global cutoff Gaussian has the smooth rescaled residual coefficient. -/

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
    ∃ ρ > 0, ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧ tsupport η ⊆ W ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ N, ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I)
          (I.prod 𝓘(ℝ, S)) ∞
          (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
            (⟨z.2, bundleGaussianResidualCoefficient s.metric s.spinConnection
              s.spinCurvatureEndomorphism 4
              (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => η (z.1.2.proj, y) • B k (z.1.2.proj, y) z.1.2.2) N z.1.1 z.2⟩ :
                TotalSpace S s.spinorCore.Fiber)) {z | (z.1.2.proj, z.2) ∈ W}) ∧
        ∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P := fun u y => η (q.1, y) • bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
            (fun k z => B k (q.1, z) v) N u y
          t ^ 2 • (deriv (fun u => P u q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2))) =
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) •
              bundleGaussianResidualCoefficient s.metric s.spinConnection
                s.spinCurvatureEndomorphism 4
                (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
                (fun k y => η (q.1, y) • B k (q.1, y) v) N t q.2 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss⟩ :=
    exists_global_cutoff_spinor_gaussian_parametrix c
  refine ⟨ρ, hρ, W, hW, hdiag, η, hηone, hηsupp, B, hB0, ?_, ?_⟩
  · intro N
    let D : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
      {z | (z.1.2.proj, z.2) ∈ W}
    have hp : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod I) ∞
        (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => (z.1.2.proj, z.2)) :=
      (((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_snd).comp
        contMDiff_fst).prodMk contMDiff_snd
    have hD : IsOpen D := hW.preimage hp.continuous
    have he : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
          normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2) D := by
      simpa only [Function.comp_apply] using! hphase.comp hp.contMDiffOn (fun _ hz => hz)
    have ha (k : ℕ) : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I)
        (I.prod 𝓘(ℝ, S)) ∞
        (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
          (⟨z.2, η (z.1.2.proj, z.2) • B k (z.1.2.proj, z.2) z.1.2.2⟩ :
            TotalSpace S s.spinorCore.Fiber)) D :=
      ((hηBsm k).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
    have h := contMDiffOn_originalGaussianResidualCoefficient_partial
      (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) s hD
      (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
      (τ := fun p => p.1) he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
      (a := fun k p y => η (p.2.proj, y) • B k (p.2.proj, y) p.2.2) N
      (fun k _ => ha k) 4
    simpa only using! h
  · intro N q hq v t ht
    dsimp only
    let _ := s.spinConnection_contMDiff
    have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2
        (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 := by
      have h := (hphase.contMDiffAt (hW.mem_nhds hq)).comp q.2
        (contMDiffAt_const.prodMk contMDiffAt_id)
      exact h.of_le (by simp)
    have ha (k : ℕ) : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, η (q.1, y) • B k (q.1, y) v⟩ : TotalSpace S s.spinorCore.Fiber))
          q.2 := by
      have h := (hηBsm k).comp
        ((contMDiff_const (c := (⟨q.1, v⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id)
      exact h.contMDiffAt.of_le (by simp)
    have heik : inner ℝ
        (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2)
        (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) =
        2 * normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 := by
      rw [real_inner_self_eq_norm_sq]
      exact norm_mgradient_normalPhase_sq (hn q.1) (hi q hq)
    have h := bundleGaussianPolynomial_residual_rescale s.metric s.spinConnection
      s.spinCurvatureEndomorphism 4
      (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
      (fun k y => η (q.1, y) • B k (q.1, y) v) N he (fun k _ => ha k) heik ht
    have hP : bundleGaussianPolynomial 4
        (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
        (fun k y => η (q.1, y) • B k (q.1, y) v) N =
        fun u y => η (q.1, y) • bundleGaussianPolynomial 4
          (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
          (fun k z => B k (q.1, z) v) N u y := by
      funext u y
      exact bundleGaussianPolynomial_smul_coefficients _ _ _ _ _ _ _
    rw [hP] at h
    simpa only using! h

end Smoothability.SpinSpinCCompatibility
