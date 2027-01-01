import Continuation.DiracCompactSpinor.All
import Continuation.DiracGaussianCutoff.NativeFamily
import Continuation.DiracResidualBounds.MonomialBounds

/-! A concrete compact family gives one residual-source bound for all unit input spinors. -/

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
      ∃ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
        ∃ A ≥ 0, ∀ x y (v : s.spinorCore.Fiber x),
          (s.spinorHermitianFiber x v v).re ≤ 1 → (x, y) ∈ tsupport η →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ 2,
            let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
              s.spinCurvatureEndomorphism z (ψ z)
            let w := ((L^[j]) (fun z => -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ 6) •
              (Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) z / (2 * t)) •
                F 6 (x, z) v))) y
            (s.spinorHermitianFiber y w w).re ≤
              A * t ^ (2 * (6 - 2 - 2 * j)) *
                Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) y / t) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss⟩ :=
    exists_global_cutoff_spinor_gaussian_parametrix c
  let D : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    {z | (z.1.2.proj, z.2) ∈ W}
  have hp : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod I) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => (z.1.2.proj, z.2)) :=
    (((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_snd).comp
      contMDiff_fst).prodMk contMDiff_snd
  let C : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    ((Icc (0 : ℝ) 1 ×ˢ {z | (s.spinorHermitianFiber z.proj z.2 z.2).re ≤ 1}) ×ˢ univ) ∩
      {z | (z.1.2.proj, z.2) ∈ tsupport η}
  have hC : IsCompact C :=
    IsCompact.inter_right
      ((isCompact_Icc.prod (s.isCompact_spinorHermitianFiber_sublevel 1)).prod isCompact_univ)
      ((isClosed_tsupport η).preimage hp.continuous)
  have hCD : C ⊆ D := fun _ hz => hηsupp hz.2
  have hD : IsOpen D := hW.preimage hp.continuous
  have he : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2) D := by
    simpa only [Function.comp_apply] using! hphase.comp hp.contMDiffOn (fun _ hz => hz)
  have hF : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I)
      (I.prod 𝓘(ℝ, S)) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        (⟨z.2, F 6 (z.1.2.proj, z.2) z.1.2.2⟩ : TotalSpace S s.spinorCore.Fiber)) D :=
    (hFsm 6).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hz => hz)
  have heik : ∀ z ∈ D, inner ℝ
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2)
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2) =
      2 * normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    intro z hz
    rw [real_inner_self_eq_norm_sq]
    exact norm_mgradient_normalPhase_sq (hn z.1.2.proj) (hi (z.1.2.proj, z.2) hz)
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_bound_iterate_originalHeatOperator_gaussian_monomial
      (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) s hD
      (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
      (τ := fun p => p.1) he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
      (σ := fun p y => F 6 (p.2.proj, y) p.2.2) hF hC hCD 6 2 (by norm_num) heik
  refine ⟨ρ, hρ, W, hW, hdiag, η, hηone, hηsupp, B, F, hB0, hsource, A, hA, ?_⟩
  intro x y v hv hxy t ht j hj
  have hz : ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y) ∈ C :=
    ⟨⟨⟨⟨ht.1.le, ht.2⟩, hv⟩, mem_univ y⟩, hxy⟩
  simpa only using! hbound ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y)
    hz ht.1.ne' j hj

end Smoothability.SpinSpinCCompatibility
