import Continuation.DiracResidualBounds.All
import Continuation.DiracGaussianResidual.NativeFamily

/-! The literal order-six residual and its first two operator powers have compact bounds. -/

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

example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
      ∃ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
        (∀ q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P := bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) (fun k y => B k (q.1, y) v) 6
          deriv (fun r => P r q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2)) =
            (-(((4 * Real.pi * t) ^ 2)⁻¹ *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
                t ^ 6) • F 6 q v) ∧
        ∀ C : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M), IsCompact C →
          (∀ z ∈ C, (z.1.2.proj, z.2) ∈ W) →
          ∃ A ≥ 0, ∀ z ∈ C, 0 < z.1.1 → ∀ j ≤ 2,
            let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
              s.spinCurvatureEndomorphism x (ψ x)
            let P := bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.2.proj, y) z.1.2.2) 6
            let v := ((L^[j]) (fun y => deriv (fun t => P t y) z.1.1 - L (P z.1.1) y)) z.2
            (s.spinorHermitianFiber z.2 v v).re ≤
              A * z.1.1 ^ (2 * (6 - 2 - 2 * j)) * Real.exp
                (-normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 / z.1.1) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, χ, hs, ht, hf, hn, hi, hphase,
      J, hJsm, hJpos, hJdiag, hJchart, W, hW, hdiag, hWU, hstable,
      R, hRdiag, hRinv, hRplus, hRminus, hAdiag, hAinv, hAact, hAiact, hApde,
      B, F, hB0, hrec, hsource, hzero, hBsm, hFsm, hBdiag, hBtransport, hres⟩ :=
    exists_smooth_spinor_gaussian_parametrix c
  refine ⟨ρ, hρ, W, hW, hdiag, B, F, ?_, hsource, ?_, ?_⟩
  · intro x
    rw [hB0]
    exact hAdiag x
  · intro q hq v t htpos
    have h := hres 6 q hq v t htpos
    have hexp : -(4 : ℝ) / 2 = -(2 : ℝ) := by norm_num
    simpa only [hexp, Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t), Real.rpow_two]
      using! h
  · intro C hC hCW
    let D : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
      {z | (z.1.2.proj, z.2) ∈ W}
    have hproj : ContMDiff
        ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod I) ∞
        (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => (z.1.2.proj, z.2)) :=
      (((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_snd).comp
        contMDiff_fst).prodMk contMDiff_snd
    have hD : IsOpen D := hW.preimage hproj.continuous
    have he : ContMDiffOn
        ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
          normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2) D := by
      simpa only [Function.comp_apply] using! hphase.comp (s := D)
        hproj.contMDiffOn (fun _ hz => hWU hz)
    have hF : ContMDiffOn
        ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
          TotalSpace.mk' S z.2 (F 6 (z.1.2.proj, z.2) z.1.2.2)) D :=
      (hFsm 6).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
        (fun _ hz => hz)
    have heik : ∀ z ∈ D, inner ℝ
        (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2)
        (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2) =
          2 * normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
      intro z hz
      rw [real_inner_self_eq_norm_sq]
      exact norm_mgradient_normalPhase_sq (hn z.1.2.proj)
        ((hi z.1.2.proj).symm ▸ hWU hz)
    obtain ⟨A, hA, hbound⟩ :=
      exists_compact_bound_iterate_originalHeatOperator_gaussian_monomial
        (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) s hD
        (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
        (τ := fun p => p.1) he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
        (σ := fun p y => F 6 (p.2.proj, y) p.2.2) hF hC hCW 6 2 (by decide) heik
    refine ⟨A, hA, ?_⟩
    intro z hz htpos j hj
    let V : Set M := {y | (z.1.2.proj, y) ∈ W}
    have hV : IsOpen V := hW.preimage (continuous_const.prodMk continuous_id)
    have heV : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) V := by
      simpa only [Function.comp_apply] using! he.comp (s := V)
        (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => hy)
    have hFV : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, F 6 (z.1.2.proj, y) z.1.2.2⟩ :
          TotalSpace S s.spinorCore.Fiber)) V := by
      simpa only [Function.comp_apply] using! hF.comp (s := V)
        (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => hy)
    let w : ∀ y, s.spinorCore.Fiber y :=
      fun y => -(((4 * Real.pi * z.1.1) ^ 2)⁻¹ * z.1.1 ^ 6) •
      (Real.exp (-normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) y /
        (2 * z.1.1)) • F 6 (z.1.2.proj, y) z.1.2.2)
    have hw : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => TotalSpace.mk' S y (w y)) V :=
      contMDiffOn_const.smul_totalSpace (F := S) (V := s.spinorCore.Fiber)
        ((Real.contDiff_exp.contMDiff.comp_contMDiffOn
          (heV.neg.div_const (2 * z.1.1))).smul_totalSpace
            (F := S) (V := s.spinorCore.Fiber) hFV)
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    let P := bundleGaussianPolynomial 4
      (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)))
      (fun k y => B k (z.1.2.proj, y) z.1.2.2) 6
    have heq : ∀ y ∈ V, w y = deriv (fun t => P t y) z.1.1 - L (P z.1.1) y := by
      intro y hy
      have h := hres 6 (z.1.2.proj, y) hy z.1.2.2 z.1.1 htpos
      have hexp : -(4 : ℝ) / 2 = -(2 : ℝ) := by norm_num
      simp only [hexp, Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * z.1.1),
        Real.rpow_two] at h
      calc
        w y = (-(((4 * Real.pi * z.1.1) ^ 2)⁻¹ *
            Real.exp (-normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) y /
              (2 * z.1.1))) * z.1.1 ^ 6) • F 6 (z.1.2.proj, y) z.1.2.2 := by
          dsimp only [w]
          rw [smul_smul]
          congr 1
          ring
        _ = _ := h.symm
    have hiter := originalHeatOperator_iterate_congr_of_eqOn s hV hw heq j (hCW z hz)
    have hiter' : ((L^[j]) w) z.2 =
        ((L^[j]) (fun y => deriv (fun t => P t y) z.1.1 - L (P z.1.1) y)) z.2 := by
      simpa only using! hiter
    have hb := hbound z hz htpos.ne' j hj
    change (s.spinorHermitianFiber z.2 (((L^[j]) w) z.2) (((L^[j]) w) z.2)).re ≤ _ at hb
    change (s.spinorHermitianFiber z.2
      (((L^[j]) (fun y => deriv (fun t => P t y) z.1.1 - L (P z.1.1) y)) z.2)
      (((L^[j]) (fun y => deriv (fun t => P t y) z.1.1 - L (P z.1.1) y)) z.2)).re ≤ _
    rw [← hiter']
    exact hb

end Smoothability.SpinSpinCCompatibility
