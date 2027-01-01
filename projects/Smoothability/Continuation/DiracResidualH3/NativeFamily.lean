import Continuation.DiracResidualH3.GraphLift
import Continuation.DiracResidualL2.NativeFamily

/-! Uniform original chiral H3 bounds for the same actual cutoff Gaussian residual family. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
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

private local instance residualH3Borel : MeasurableSpace M := borel M
private local instance residualH3BorelSpace : BorelSpace M := ⟨rfl⟩
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete
variable {J : Type*} [Fintype J]
  (ζ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ζ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ζ j) ⊆ s.smoothFrameLiftCover.cover (b j))
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "j₊" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "j₋" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
private local instance consumerSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle


private local instance nativePositiveH3NormedAddCommGroup : NormedAddCommGroup W₊ :=
  inferInstance
private local instance nativePositiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (nativePositiveH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativePositiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (nativePositiveH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ζ a b ha hb)

private local instance nativeNegativeH3NormedAddCommGroup : NormedAddCommGroup W₋ :=
  inferInstance
private local instance nativeNegativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (nativeNegativeH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativeNegativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (nativeNegativeH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ζ a b ha hb)

omit [Nonempty M] in
private theorem exists_positive_H3_witness_bound :
    ∃ K ≥ 0, ∀ (ψ Φ : s.SmoothSpinorL2),
      (∀ y,
        let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
          s.spinCurvatureEndomorphism z (σ z)
        s.toSpinorSection Φ y = s.toSpinorSection ψ y -
          (2 : ℝ) • L (s.toSpinorSection ψ) y + L (L (s.toSpinorSection ψ)) y) →
      ∃ u : W₊, j₊ u = e₊ (positiveNativeSmoothL2Projection s ψ) ∧
        ‖u‖ ≤ K * ‖s.spinorL2Embedding Φ‖ := by
  refine (exists_positiveDiracEnergyResolventSqH3_graph_forcing_bound
    s ζ a b ha hb).elim ?_
  intro K hK
  refine ⟨K, hK.1, ?_⟩
  intro ψ Φ hΦ
  let Q := positiveDiracEnergyResolventSqH3 s ζ a b ha hb
  exact ⟨Q (e₊ (positiveNativeSmoothL2Projection s Φ)), hK.2 ψ Φ hΦ⟩

omit [Nonempty M] in
private theorem exists_negative_H3_witness_bound :
    ∃ K ≥ 0, ∀ (ψ Φ : s.SmoothSpinorL2),
      (∀ y,
        let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
          s.spinCurvatureEndomorphism z (σ z)
        s.toSpinorSection Φ y = s.toSpinorSection ψ y -
          (2 : ℝ) • L (s.toSpinorSection ψ) y + L (L (s.toSpinorSection ψ)) y) →
      ∃ u : W₋, j₋ u = e₋ (negativeNativeSmoothL2Projection s ψ) ∧
        ‖u‖ ≤ K * ‖s.spinorL2Embedding Φ‖ := by
  refine (exists_negativeDiracEnergyResolventSqH3_graph_forcing_bound
    s ζ a b ha hb).elim ?_
  intro K hK
  refine ⟨K, hK.1, ?_⟩
  intro ψ Φ hΦ
  let Q := negativeDiracEnergyResolventSqH3 s ζ a b ha hb
  exact ⟨Q (e₋ (negativeNativeSmoothL2Projection s Φ)), hK.2 ψ Φ hΦ⟩

omit [Nonempty M] in
private theorem exists_H3_witness_bound :
    ∃ K ≥ 0, ∀ (ψ Φ : s.SmoothSpinorL2),
      (∀ y,
        let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
          s.spinCurvatureEndomorphism z (σ z)
        s.toSpinorSection Φ y = s.toSpinorSection ψ y -
          (2 : ℝ) • L (s.toSpinorSection ψ) y + L (L (s.toSpinorSection ψ)) y) →
      ∃ uPos : W₊, ∃ uNeg : W₋,
        j₊ uPos = e₊ (positiveNativeSmoothL2Projection s ψ) ∧
        j₋ uNeg = e₋ (negativeNativeSmoothL2Projection s ψ) ∧
        ‖uPos‖ ≤ K * ‖s.spinorL2Embedding Φ‖ ∧
        ‖uNeg‖ ≤ K * ‖s.spinorL2Embedding Φ‖ := by
  refine (exists_positive_H3_witness_bound (s := s) ζ a b ha hb).elim ?_
  intro Kp hp
  refine (exists_negative_H3_witness_bound (s := s) ζ a b ha hb).elim ?_
  intro Kn hn
  refine ⟨Kp + Kn, add_nonneg hp.1 hn.1, ?_⟩
  intro ψ Φ hΦ
  refine (hp.2 ψ Φ hΦ).elim ?_
  intro uPos huPos
  refine (hn.2 ψ Φ hΦ).elim ?_
  intro uNeg huNeg
  refine ⟨uPos, uNeg, huPos.1, huNeg.1, ?_, ?_⟩
  · exact huPos.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn.1) (norm_nonneg _))
  · exact huNeg.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.1) (norm_nonneg _))

omit [Nonempty M] in
private theorem uniform_H3_residual_bound
    (R : ℕ → ℝ → TotalSpace S s.spinorCore.Fiber → ∀ y : M, s.spinorCore.Fiber y)
    (hR : ∀ N t, 0 < t → ∀ p, ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (R N t p y)))
    (hforcing : ∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
      ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
        ∀ t ∈ Ioc (0 : ℝ) 1, ∃ Φ : s.SmoothSpinorL2,
          (∀ y,
            let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
              s.spinCurvatureEndomorphism z (σ z)
            let r := R N t ⟨x, v⟩
            s.toSpinorSection Φ y = r y - (2 : ℝ) • L r y + L (L r) y) ∧
          ‖s.spinorL2Embedding Φ‖ ≤ C) :
    ∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
      ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
        ∀ t ∈ Ioc (0 : ℝ) 1, ∃ r : s.SmoothSpinorL2,
          (∀ y, s.toSpinorSection r y = R N t ⟨x, v⟩ y) ∧
          ∃ uPos : W₊, ∃ uNeg : W₋,
            j₊ uPos = e₊ (positiveNativeSmoothL2Projection s r) ∧
            j₋ uNeg = e₋ (negativeNativeSmoothL2Projection s r) ∧
            ‖uPos‖ ≤ C ∧ ‖uNeg‖ ≤ C := by
  intro N hN
  refine (hforcing N hN).elim ?_
  intro C hCspec
  refine (exists_H3_witness_bound (s := s) ζ a b ha hb).elim ?_
  intro K hK
  refine ⟨K * C, mul_nonneg hK.1 hCspec.1, ?_⟩
  intro x v hv t ht
  refine (hCspec.2 x v hv t ht).elim ?_
  intro Φ hΦspec
  let r : s.SmoothSpinorL2 := ⟨R N t ⟨x, v⟩, hR N t ht.1 ⟨x, v⟩⟩
  have hr : (s.toSpinorSection r : ∀ y : M, s.spinorCore.Fiber y) = R N t ⟨x, v⟩ := rfl
  have hgraph : ∀ y,
      let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
        s.spinCurvatureEndomorphism z (σ z)
      s.toSpinorSection Φ y = s.toSpinorSection r y -
        (2 : ℝ) • L (s.toSpinorSection r) y + L (L (s.toSpinorSection r)) y := by
    intro y
    dsimp only
    rw [hr]
    exact hΦspec.1 y
  refine (hK.2 r Φ hgraph).elim ?_
  intro uPos huPos
  refine huPos.elim ?_
  intro uNeg hu
  exact ⟨r, fun _ => rfl, uPos, uNeg, hu.1, hu.2.1,
    hu.2.2.1.trans (mul_le_mul_of_nonneg_left hΦspec.2 hK.1),
    hu.2.2.2.trans (mul_le_mul_of_nonneg_left hΦspec.2 hK.1)⟩

omit [Nonempty M] in
private theorem native_H3_residual_bound (ρ : ℝ)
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
              ‖s.spinorL2Embedding ψ‖ ≤ C) →
    (∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
          ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∃ r : s.SmoothSpinorL2,
              (∀ y,
                let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                  s.spinCurvatureEndomorphism z (σ z)
                let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                  η (x, z) • bundleGaussianPolynomial 4
                    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                    (fun k w => B k (x, w) v) N u z
                s.toSpinorSection r y = deriv (fun u => Q u y) t - L (Q t) y) ∧
              ∃ uPos : W₊, ∃ uNeg : W₋,
                j₊ uPos = e₊ (positiveNativeSmoothL2Projection s r) ∧
                j₋ uNeg = e₋ (negativeNativeSmoothL2Projection s r) ∧
                ‖uPos‖ ≤ C ∧ ‖uNeg‖ ≤ C) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ hjoint hforcing
  let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
    s.spinCurvatureEndomorphism y (σ y)
  let Q := fun N (p : TotalSpace S s.spinorCore.Fiber) u y =>
    η (p.proj, y) • bundleGaussianPolynomial 4
      (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
      (fun k w => B k (p.proj, w) p.2) N u y
  let R := fun N t (p : TotalSpace S s.spinorCore.Fiber) y =>
    deriv (fun u => Q N p u y) t - L (Q N p t) y
  refine uniform_H3_residual_bound (s := s) ζ a b ha hb R ?_ ?_
  · intro N t ht p
    have h := (hjoint N 0).comp (s := univ)
      ((contMDiff_const (c := (t, p))).prodMk contMDiff_id).contMDiffOn (fun _ _ => ht)
    simp only [Function.iterate_zero_apply] at h
    dsimp only [Function.comp_def, id] at h
    rw [← contMDiffOn_univ]
    simpa only [L, Q, R] using! h
  · intro N hN
    refine (hforcing N hN).elim ?_
    intro C hC
    refine ⟨C, hC.1, ?_⟩
    intro x v hv t ht
    refine (hC.2 x v hv t ht).elim ?_
    intro Φ hΦ
    refine ⟨Φ, ?_, hΦ.2⟩
    intro y
    have hy := hΦ.1 y
    dsimp +instances only [L, Q, R, bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hy ⊢
    convert (sameFun := false) hy

/-- The same actual cutoff Gaussian family has uniformly bounded original chiral H3 residuals
for every expansion order at least six, tied through the actual L2 inclusions to a smooth
section with the literal residual values. Every earlier producer identity and bound is retained. -/
theorem exists_spinor_gaussian_parametrix_with_H3_residual_bound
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
        (∀ N : ℕ, 6 ≤ N → ∃ C ≥ 0,
          ∀ x (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∃ r : s.SmoothSpinorL2,
              (∀ y,
                let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
                  s.spinCurvatureEndomorphism z (σ z)
                let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z =>
                  η (x, z) • bundleGaussianPolynomial 4
                    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                    (fun k w => B k (x, w) v) N u z
                s.toSpinorSection r y = deriv (fun u => Q u y) t - L (Q t) y) ∧
              ∃ uPos : W₊, ∃ uNeg : W₋,
                j₊ uPos = e₊ (positiveNativeSmoothL2Projection s r) ∧
                j₋ uNeg = e₋ (negativeNativeSmoothL2Projection s r) ∧
                ‖uPos‖ ≤ C ∧ ‖uNeg‖ ≤ C) ∧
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
  refine (exists_spinor_gaussian_parametrix_with_L2_graph_forcing_bound (s := s) c).elim ?_
  intro ρ hρspec
  have hρ := hρspec.1
  refine hρspec.2.elim ?_
  intro W ht0
  have hW := ht0.1
  have ht1 := ht0.2
  have hdiag := ht1.1
  have ht2 := ht1.2
  have hn := ht2.1
  have ht3 := ht2.2
  have hi := ht3.1
  have ht4 := ht3.2
  have hphase := ht4.1
  have ht5 := ht4.2
  refine ht5.elim ?_
  intro η ht6
  have hηone := ht6.1
  have ht7 := ht6.2
  have hηsupp := ht7.1
  have ht8 := ht7.2
  have hηrange := ht8.1
  have ht9 := ht8.2
  refine ht9.elim ?_
  intro B ht10
  refine ht10.elim ?_
  intro F ht11
  have hB0 := ht11.1
  have ht12 := ht11.2
  have hrec := ht12.1
  have ht13 := ht12.2
  have hsource := ht13.1
  have ht14 := ht13.2
  have hBsm := ht14.1
  have ht15 := ht14.2
  have hFsm := ht15.1
  have ht16 := ht15.2
  have hres := ht16.1
  have ht17 := ht16.2
  have hηBsm := ht17.1
  have ht18 := ht17.2
  have hgauss := ht18.1
  have ht19 := ht18.2
  have hjoint := ht19.1
  have ht20 := ht19.2
  have hforcing := ht20.1
  have ht21 := ht20.2
  have hbound := ht21
  refine ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
    B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, hjoint, ?_, ?_, hbound⟩
  · intro N hN
    refine (hforcing N hN).elim ?_
    intro C hCspec
    refine ⟨C, hCspec.1, ?_⟩
    intro x v hv t ht
    refine (hCspec.2 x v hv t ht).elim ?_
    intro ψ hψ
    refine ⟨ψ, ?_, hψ.2⟩
    intro y
    have hy := hψ.1 y
    dsimp +instances only [bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hy ⊢
    convert (sameFun := false) hy
  · refine native_H3_residual_bound (s := s) ζ a b ha hb ρ η B hjoint ?_
    intro N hN
    refine (hforcing N hN).elim ?_
    intro C hCspec
    refine ⟨C, hCspec.1, ?_⟩
    intro x v hv t ht
    refine (hCspec.2 x v hv t ht).elim ?_
    intro ψ hψ
    refine ⟨ψ, ?_, hψ.2⟩
    intro y
    have hy := hψ.1 y
    dsimp +instances only [bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hy ⊢
    convert (sameFun := false) hy

end Smoothability.SpinSpinCCompatibility
