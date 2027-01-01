import Continuation.DiracResidualRegularity.Regularity
import Continuation.DiracGlobalResidual.NativeBound

/-! Joint positive-time residual regularity for the same globally bounded native family. -/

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

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem native_residual_joint_regular
    (ρ : ℝ) {W : Set (M × M)} (hW : IsOpen W)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯) (hηsupp : tsupport η ⊆ W)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hBsm : ∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W}) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
        (∀ N j : ℕ,
          let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
            s.spinCurvatureEndomorphism y (ψ y)
          let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
            η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) N u y
          let R := fun (t : ℝ) (p : TotalSpace S s.spinorCore.Fiber) y =>
            deriv (fun u => Q p u y) t - L (Q p t) y
          ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
              (⟨z.2, ((L^[j]) (R z.1.1 z.1.2)) z.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | 0 < z.1.1}) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ hphase N j
  let D : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) := {z | 0 < z.1.1}
  let U : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    D ∩ {z | (z.1.2.proj, z.2) ∈ W}
  have hp : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod I) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => (z.1.2.proj, z.2)) :=
    (((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_snd).comp
      contMDiff_fst).prodMk contMDiff_snd
  have hD : IsOpen D := isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
  have hU : IsOpen U := hD.inter (hW.preimage hp.continuous)
  have he : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2) U := by
    simpa only [Function.comp_apply] using! hphase.comp (s := U) hp.contMDiffOn (fun _ hz => hz.2)
  have hη : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => η (z.1.2.proj, z.2)) :=
    η.contMDiff.comp hp
  have hs : tsupport
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => η (z.1.2.proj, z.2)) ∩ D ⊆ U := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    apply hηsupp
    by_contra hnot
    have heq := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      (hp.continuous.continuousAt (x := z))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hz.1
  have ha (k : ℕ) : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I)
      (I.prod 𝓘(ℝ, S)) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        (⟨z.2, B k (z.1.2.proj, z.2) z.1.2.2⟩ : TotalSpace S s.spinorCore.Fiber)) U :=
    (hBsm k).comp (s := U) ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hz => hz.2)
  exact contMDiffOn_iterate_originalCutoffGaussianResidual_partial
    (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) s 4 hU hD
    (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
    (τ := fun p => p.1) (η := fun z => η (z.1.2.proj, z.2))
    he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
    (fun _ hz => hz.1) hη.contMDiffOn hs
    (a := fun k p y => B k (p.2.proj, y) p.2.2) N (fun k _ => ha k) j

/-- The same actual cutoff spinor parametrix has jointly smooth positive-time residual
under every finite original operator iterate, together with the global unit-input bounds.
All native coefficient, recurrence, source and diagonal normalization laws are retained. -/
theorem exists_spinor_gaussian_parametrix_with_smooth_bounded_residual
    (c : s.SmoothFrameLiftCover) :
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
          let P : ℝ → ∀ z : M, s.spinorCore.Fiber z := bundleGaussianPolynomial 4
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
        (∀ N t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ :
                TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N j : ℕ,
          let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
            s.spinCurvatureEndomorphism y (ψ y)
          let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
            η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) N u y
          let R := fun (t : ℝ) (p : TotalSpace S s.spinorCore.Fiber) y =>
            deriv (fun u => Q p u y) t - L (Q p t) y
          ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
              (⟨z.2, ((L^[j]) (R z.1.1 z.1.2)) z.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | 0 < z.1.1}) ∧
        ∀ N r : ℕ, 2 + 2 * r ≤ N → ∃ A ≥ 0,
          ∀ x y (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
              let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
                s.spinCurvatureEndomorphism z (ψ z)
              let Q := fun u z => η (x, z) • bundleGaussianPolynomial 4
                (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                (fun k w => B k (x, w) v) N u z
              let R : ∀ z : M, s.spinorCore.Fiber z :=
                fun z => deriv (fun u => Q u z) t - L (Q t) z
              let w := ((L^[j]) R) y
              (s.spinorHermitianFiber y w w).re ≤ A := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hbound⟩ :=
    exists_spinor_gaussian_parametrix_with_global_residual_bound c
  refine ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
    B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, ?_, hbound⟩
  exact native_residual_joint_regular (s := s) ρ hW η hηsupp B hBsm hphase

end Smoothability.SpinSpinCCompatibility
