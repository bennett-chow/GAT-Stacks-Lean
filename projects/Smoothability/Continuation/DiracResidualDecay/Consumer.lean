import Continuation.DiracResidualDecay.All
import Continuation.DiracCompactSpinor.All
import Continuation.DiracGaussianCutoff.NativeFamily
import Continuation.DiracResidualPolynomial.CoefficientScaling
import Continuation.DiracGaussianDecay.PhasePositivity

/-! The full actual cutoff residual decays uniformly away from a neighborhood of the diagonal. -/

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
    ∃ ρ > 0, ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      ∃ V : Set (M × M), IsOpen V ∧ (∀ x, (x, x) ∈ V) ∧ (∀ q ∈ V, η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        ∀ N r (b : ℝ), ∃ A ≥ 0, ∀ x y (v : s.spinorCore.Fiber x),
          (s.spinorHermitianFiber x v v).re ≤ 1 → (x, y) ∈ tsupport η → (x, y) ∉ V →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
            let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
              s.spinCurvatureEndomorphism z (ψ z)
            let Q := fun u z => η (x, z) • bundleGaussianPolynomial 4
              (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (x, w) v) N u z
            let R := fun z => deriv (fun u => Q u z) t - L (Q t) z
            let w := ((L^[j]) R) y
            (s.spinorHermitianFiber y w w).re ≤ A * t ^ b := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss⟩ :=
    exists_global_cutoff_spinor_gaussian_parametrix c
  obtain ⟨V, hV, hdiagV, hηV⟩ := eventually_nhdsSet_iff_exists.mp hηone
  have hdV (x : M) : (x, x) ∈ V := hdiagV rfl
  refine ⟨ρ, hρ, η, V, hV, hdV, hηV, B, hB0, ?_⟩
  intro N r b
  let D : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    {z | (z.1.2.proj, z.2) ∈ W}
  have hp : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod I) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => (z.1.2.proj, z.2)) :=
    (((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_snd).comp
      contMDiff_fst).prodMk contMDiff_snd
  let C : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    ((Icc (0 : ℝ) 1 ×ˢ {z | (s.spinorHermitianFiber z.proj z.2 z.2).re ≤ 1}) ×ˢ univ) ∩
      {z | (z.1.2.proj, z.2) ∈ tsupport η ∩ Vᶜ}
  have hC : IsCompact C := IsCompact.inter_right
    ((isCompact_Icc.prod (s.isCompact_spinorHermitianFiber_sublevel 1)).prod isCompact_univ)
    (((isClosed_tsupport η).inter hV.isClosed_compl).preimage hp.continuous)
  have hCD : C ⊆ D := fun _ hz => hηsupp hz.2.1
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
  have heik : ∀ z ∈ D, inner ℝ
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2)
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2) =
      2 * normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    intro z hz
    rw [real_inner_self_eq_norm_sq]
    exact norm_mgradient_normalPhase_sq (hn z.1.2.proj) (hi (z.1.2.proj, z.2) hz)
  have hpos : ∀ z ∈ C,
      0 < normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    intro z hz
    apply (normalPhase_pos_iff (hn z.1.2.proj) (hi (z.1.2.proj, z.2) (hCD hz))).mpr
    intro heq
    apply hz.2.2
    rw [heq]
    exact hdV z.1.2.proj
  have hgap : ∃ d > 0, ∀ z ∈ C,
      d ≤ normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    rcases C.eq_empty_or_nonempty with hzero | hne
    · refine ⟨1, by norm_num, ?_⟩
      simp only [hzero, notMem_empty, false_implies, implies_true]
    · obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne (he.continuousOn.mono hCD)
      exact ⟨_, hpos z hz, fun q hq => hmin hq⟩
  obtain ⟨d, hd, hgap⟩ := hgap
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_bound_iterate_originalHeatOperator_gaussian_residual_offDiagonal
      (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) s hD
      (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
      (τ := fun p => p.1) he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
      (a := fun k p y => η (p.2.proj, y) • B k (p.2.proj, y) p.2.2) N
      (fun k _ => ha k) hC hCD hd hgap r b 1 heik
  refine ⟨A, hA, ?_⟩
  intro x y v hv hxy hxyV t ht j hj
  have hz : ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y) ∈ C :=
    ⟨⟨⟨⟨ht.1.le, ht.2⟩, hv⟩, mem_univ y⟩, hxy, hxyV⟩
  have hb := hbound ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y) hz ht j hj
  have hQ : bundleGaussianPolynomial 4
      (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
      (fun k z => η (x, z) • B k (x, z) v) N =
      fun u z => η (x, z) • bundleGaussianPolynomial 4
        (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
        (fun k w => B k (x, w) v) N u z := by
    funext u z
    exact bundleGaussianPolynomial_smul_coefficients _ _ _ _ _ _ _
  dsimp only at hb
  erw [hQ] at hb
  simpa only using! hb

end Smoothability.SpinSpinCCompatibility
