import Continuation.DiracResidualRegularity.All

/-! The original order-six residual gives a globally smooth graph-forcing section. -/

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

private def graphForcingSection (R : ∀ y : M, s.spinorCore.Fiber y) : ∀ y, s.spinorCore.Fiber y :=
  let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
    s.spinCurvatureEndomorphism y (ψ y)
  fun y => R y - (2 : ℝ) • L R y + L (L R) y

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem graph_forcing_regular (R : ∀ y : M, s.spinorCore.Fiber y)
    (hR : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (R y))) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (graphForcingSection (s := s) R y)) := by
  let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
    s.spinCurvatureEndomorphism y (ψ y)
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (L R y)) := by
    rw [← contMDiffOn_univ]
    simpa only [Function.iterate_one] using!
      contMDiffOn_iterate_originalHeatOperator s isOpen_univ hR.contMDiffOn 1
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (L (L R) y)) := by
    rw [← contMDiffOn_univ]
    simpa only [Function.iterate_one] using!
      contMDiffOn_iterate_originalHeatOperator s isOpen_univ h1.contMDiffOn 1
  simpa only [graphForcingSection, neg_smul, sub_eq_add_neg] using!
    (hR.add_bundle ((contMDiff_const (c := (-2 : ℝ))).smul_totalSpace h1)).add_bundle h2

example (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        ∀ x (v : s.spinorCore.Fiber x) (t : ℝ), 0 < t →
          let L := fun ψ y => rawBundleConnLap s.metric s.spinConnection ψ y -
            s.spinCurvatureEndomorphism y (ψ y)
          let Q : ℝ → ∀ y : M, s.spinorCore.Fiber y := fun u y =>
            η (x, y) • bundleGaussianPolynomial 4
            (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
            (fun k w => B k (x, w) v) 6 u y
          let R : ∀ y : M, s.spinorCore.Fiber y := fun y => deriv (fun u => Q u y) t - L (Q t) y
          ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
            (fun y => TotalSpace.mk' S y (graphForcingSection (s := s) R y)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint, hbound⟩ :=
    exists_spinor_gaussian_parametrix_with_smooth_bounded_residual c
  refine ⟨ρ, hρ, η, hηone, B, hB0, ?_⟩
  intro x v t ht
  have h := (hjoint 6 0).comp (s := univ)
    ((contMDiff_const (c := (t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)))).prodMk
      contMDiff_id).contMDiffOn (fun _ _ => ht)
  simp only [Function.iterate_zero_apply] at h
  have hG := graph_forcing_regular (s := s) _ (contMDiffOn_univ.mp h)
  dsimp only [id] at hG
  exact hG

end Smoothability.SpinSpinCCompatibility
