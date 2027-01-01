import Continuation.DiracGaussianCutoff.CutoffExists
import Continuation.DiracGaussianCutoff.BundleSupport
import Continuation.DiracGaussianResidual.NativeFamily
import Continuation.DiracPartialConnection.BundleOperations

/-! Global smooth cutoffs of the same original finite spinor parametrices. -/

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

/-- The original spinor coefficient family admits a single smooth cutoff, equal to one
near the whole diagonal. Every finite Gaussian column is globally smooth after cutting off;
the original recurrence, source and local residual are retained for the same family. -/
theorem exists_global_cutoff_spinor_gaussian_parametrix (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
        tsupport η ⊆ W ∧ (∀ q, η q ∈ Icc 0 1) ∧
      ∃ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ n q, B (n + 1) q = spinorRadialTransportIntegral s ρ n (B 0) (F n) q) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P := bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
            (fun k y => B k (q.1, y) v) N
          deriv (fun r => P r q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2)) =
            (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
                t ^ N) • F N q v) ∧
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) ∧
        ∀ N t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ :
                TotalSpace S s.spinorCore.Fiber)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, χ, hs, ht, hf, hn, hi, hphase,
      J, hJsm, hJpos, hJdiag, hJchart, W, hW, hdiag, hWU, hstable,
      R, hRdiag, hRinv, hRplus, hRminus, hAdiag, hAinv, hAact, hAiact, hApde,
      B, F, hB0, hrec, hsource, hzero, hBsm, hFsm, hBdiag, hBtransport, hres⟩ :=
    exists_smooth_spinor_gaussian_parametrix c
  obtain ⟨η, hηone, hηsupp, hηrange⟩ :=
    exists_contMDiffMap_one_nhds_tsupport_subset (I.prod I) isClosed_diagonal hW
      (fun q hq => by
        rcases q with ⟨x, y⟩
        change x = y at hq
        subst y
        exact hdiag x) (n := (⊤ : ℕ∞))
  let D : Set (TotalSpace S s.spinorCore.Fiber × M) := {z | (z.1.proj, z.2) ∈ W}
  have hp : ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod I) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M => (z.1.proj, z.2)) :=
    ((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_fst).prodMk contMDiff_snd
  have hD : IsOpen D := hW.preimage hp.continuous
  have hη : ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M => η (z.1.proj, z.2)) :=
    η.contMDiff.comp hp
  have hsupport : tsupport
      (fun z : TotalSpace S s.spinorCore.Fiber × M => η (z.1.proj, z.2)) ⊆ D := by
    intro z hz
    by_contra hzD
    have hzη : (z.1.proj, z.2) ∉ tsupport η := fun h => hzD (hηsupp h)
    have heq := (notMem_tsupport_iff_eventuallyEq.mp hzη).comp_tendsto
      (hp.continuous.continuousAt (x := z))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hz
  refine ⟨ρ, hρ, W, hW, hdiag, hn, (fun q hq => (hi q.1).symm ▸ hWU hq),
    hphase.mono hWU, η, hηone, hηsupp, hηrange, B, F, ?_, ?_, hsource, hBsm, hFsm,
    hres, ?_, ?_⟩
  · intro x
    rw [hB0]
    exact hAdiag x
  · simpa only [hB0] using hrec
  · intro n
    exact hη.contMDiffOn.smul_totalSpace_of_tsupport (hBsm n) hD hsupport contMDiff_snd
  · intro N t
    have he : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)) z.2) D := by
      simpa only [Function.comp_apply] using!
        hphase.comp hp.contMDiffOn (fun _ hz => hWU hz)
    have hsum := (contMDiff_snd.contMDiffOn (s := D)).sum_bundle
      (V := s.spinorCore.Fiber) (F := S) (Finset.range (N + 1))
      (fun k _ => (contMDiffOn_const (c := t ^ k)).smul_totalSpace (hBsm k))
    have hG := (contMDiffOn_const (c := (4 * Real.pi * t) ^ (-(4 : ℝ) / 2))).mul
      (Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * t)))
    have hgauss := hG.smul_totalSpace hsum
    exact hη.contMDiffOn.smul_totalSpace_of_tsupport hgauss hD hsupport contMDiff_snd

end Smoothability.SpinSpinCCompatibility
