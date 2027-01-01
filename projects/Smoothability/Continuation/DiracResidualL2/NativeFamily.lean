import Continuation.DiracResidualL2.GraphForcing
import Continuation.DiracResidualRegularity.NativeFamily

/-! Original L2 graph-forcing bounds for the same actual smooth bounded residual family. -/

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

omit [I.Boundaryless] [Nonempty M] in
private theorem native_L2_graph_bound (ρ : ℝ)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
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
            {z | 0 < z.1.1}) →
    (∀ N r : ℕ, 2 + 2 * r ≤ N → ∃ A ≥ 0,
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
              (s.spinorHermitianFiber y w w).re ≤ A) →
    (∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
          ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∃ ψ : s.SmoothSpinorL2,
              (∀ y,
                let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                  s.spinCurvatureEndomorphism z (σ z)
                let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                  η (x, z) • bundleGaussianPolynomial 4
                    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                    (fun k w => B k (x, w) v) N u z
                let R := fun z => deriv (fun u => Q u z) t - L (Q t) z
                s.toSpinorSection ψ y = R y - (2 : ℝ) • L R y + L (L R) y) ∧
              ‖s.spinorL2Embedding ψ‖ ≤ C) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ hjoint hbound N hN
  obtain ⟨A, hA, hb⟩ := hbound N 2 hN
  refine ⟨Real.sqrt (64 * A * (s.metricVolume univ).toReal), Real.sqrt_nonneg _, ?_⟩
  intro x v hv t ht
  have h := (hjoint N 0).comp (s := univ)
    ((contMDiff_const (c := (t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)))).prodMk
      contMDiff_id).contMDiffOn (fun _ _ => ht.1)
  simp only [Function.iterate_zero_apply] at h
  dsimp only [Function.comp_def, id] at h
  let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
    s.spinCurvatureEndomorphism y (σ y)
  let Q : ℝ → ∀ y : M, s.spinorCore.Fiber y := fun u y =>
    η (x, y) • bundleGaussianPolynomial 4
      (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) (fun k w => B k (x, w) v) N u y
  let R : ∀ y : M, s.spinorCore.Fiber y := fun y => deriv (fun u => Q u y) t - L (Q t) y
  have hR : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (R y)) := by
    rw [← contMDiffOn_univ]
    simpa only [L, Q, R] using! h
  have hG := exists_smoothSpinorL2_graph_forcing_of_iterate_bound (s := s) R hR A
    (fun y j hj => by simpa only [L, Q, R] using! hb x y v hv t ht j hj)
  dsimp only [id] at hG
  obtain ⟨ψ, hval, hnorm⟩ := hG
  refine ⟨ψ, ?_, hnorm⟩
  intro y
  simpa only [R, Q, L] using! hval y

/-- The actual cutoff Gaussian family has uniformly bounded original `L2` graph forcing
for every expansion order at least six. The forcing section is explicitly tied to the literal
original residual, and all previously established geometric laws and bounds are retained. -/
theorem exists_spinor_gaussian_parametrix_with_L2_graph_forcing_bound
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
        (∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
          ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∃ ψ : s.SmoothSpinorL2,
              (∀ y,
                let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                  s.spinCurvatureEndomorphism z (σ z)
                let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                  η (x, z) • bundleGaussianPolynomial 4
                    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                    (fun k w => B k (x, w) v) N u z
                let R := fun z => deriv (fun u => Q u z) t - L (Q t) z
                s.toSpinorSection ψ y = R y - (2 : ℝ) • L R y + L (L R) y) ∧
              ‖s.spinorL2Embedding ψ‖ ≤ C) ∧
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
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint, hbound⟩ :=
    exists_spinor_gaussian_parametrix_with_smooth_bounded_residual c
  refine ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
    B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint, ?_, hbound⟩
  exact native_L2_graph_bound (s := s) ρ η B hjoint hbound

end Smoothability.SpinSpinCCompatibility
