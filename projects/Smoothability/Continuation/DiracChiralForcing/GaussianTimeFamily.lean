import Continuation.DiracL2TimeDerivative.All
import Continuation.DiracResidualRegularity.All

/-! Original L2 time curves for a prescribed native cutoff Gaussian family. -/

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

private abbrev consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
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

section CutoffTime
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [Nonempty M] [T2Space M] in
private theorem cutoff_gaussian_time_regular
    (d : ℝ) {U D : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ} {η : P × M → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    (hτpos : ∀ z ∈ U, 0 < τ z.1)
    (hη : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ η D) (hs : tsupport η ∩ D ⊆ U)
    {a : ℕ → P → ∀ x, s.spinorCore.Fiber x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (a k z.1 z.2)) U) :
    let Q := fun p u x => η (p, x) • bundleGaussianPolynomial d (e p) (fun k => a k p) N u x
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (Q z.1 (τ z.1) z.2)) D ∧
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (deriv (fun u => Q z.1 u z.2) (τ z.1))) D := by
  let Q := fun p u x => η (p, x) • bundleGaussianPolynomial d (e p) (fun k => a k p) N u x
  have hQ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (Q z.1 (τ z.1) z.2)) D :=
    hη.smul_totalSpace_of_tsupport_inter
      (contMDiffOn_bundleGaussianPolynomial d he hτ (fun z hz => (hτpos z hz).ne') N ha)
      hU hs contMDiff_snd.contMDiffOn
  have hdt := hη.smul_totalSpace_of_tsupport_inter
    (contMDiffOn_deriv_bundleGaussianPolynomial d he hτ hτpos N ha)
    hU hs contMDiff_snd.contMDiffOn
  have htime : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (deriv (fun u => Q z.1 u z.2) (τ z.1))) D := by
    apply hdt.congr
    intro z hz
    congr 1
    exact deriv_const_smul_field (η z) _
  exact ⟨hQ, htime⟩

end CutoffTime

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [Nonempty M] [T2Space M] in
private theorem native_gaussian_joint_regular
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
        ∀ N : ℕ,
          let Q := fun (p : TotalSpace S s.spinorCore.Fiber) u y =>
            η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) N u y
          ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
              TotalSpace.mk' S z.2 (Q z.1.2 z.1.1 z.2)) {z | 0 < z.1.1} ∧
          ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
              TotalSpace.mk' S z.2 (deriv (fun u => Q z.1.2 u z.2) z.1.1))
            {z | 0 < z.1.1} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ hphase N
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
  exact cutoff_gaussian_time_regular (s := s)
    (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) 4 hU
    (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
    (τ := fun p => p.1) (η := fun z => η (z.1.2.proj, z.2))
    he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
    (fun _ hz => hz.1) hη.contMDiffOn hs
    (a := fun k p y => B k (p.2.proj, y) p.2.2) N (fun k _ => ha k)

omit [I.Boundaryless] [T2Space M] [Nonempty M] in
private theorem positiveTime_L2_family (Q : ℝ → ∀ y : M, s.spinorCore.Fiber y)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : ℝ × M => TotalSpace.mk' S z.2 (Q z.1 z.2)) {z | 0 < z.1})
    (hD : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : ℝ × M => TotalSpace.mk' S z.2 (deriv (fun u => Q u z.2) z.1))
      {z | 0 < z.1})
    (hd : ∀ t, 0 < t → ∀ y, HasDerivAt (fun u => Q u y) (deriv (fun u => Q u y) t) t) :
    ∃ f f' : ℝ → s.SmoothSpinorL2, ∀ t, 0 < t →
      (∀ y, s.toSpinorSection (f t) y = Q t y) ∧
      (∀ y, s.toSpinorSection (f' t) y = deriv (fun u => Q u y) t) ∧
      HasDerivAt f (f' t) t ∧
      HasDerivAt (fun u => s.spinorL2Embedding (f u)) (s.spinorL2Embedding (f' t)) t := by
  have hs (σ : ℝ → ∀ y : M, s.spinorCore.Fiber y)
      (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : ℝ × M => TotalSpace.mk' S z.2 (σ z.1 z.2)) {z | 0 < z.1})
      (t : ℝ) (ht : 0 < t) : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => TotalSpace.mk' S y (σ t y)) := by
    have h := hσ.comp (s := univ)
      ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn (fun _ _ => ht)
    rw [← contMDiffOn_univ]
    simpa only [Function.comp_def, id] using! h
  refine (s.exists_smoothSpinorL2_time_family isOpen_Ioi Q
    (fun t y => deriv (fun u => Q u y) t) (hs Q hQ)
    (hs (fun t y => deriv (fun u => Q u y) t) hD) hd
    (hD.continuousOn.mono (fun _ hz => hz.1))).elim ?_
  intro f hf
  refine hf.elim ?_
  intro f' hf'
  refine ⟨f, f', ?_⟩
  intro t ht
  have h := hf' t ht
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  exact (s.spinorL2Embedding.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    h.2.2

omit [I.Boundaryless] [T2Space M] [Nonempty M] in
/-- A prescribed native Gaussian family has original smooth L2 curves with literal values,
literal time derivatives and genuine derivatives in the original norm and completion. -/
theorem exists_nativeGaussian_smoothL2_time_family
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
    ∀ N (p : TotalSpace S s.spinorCore.Fiber),
      let Q := fun u y => η (p.proj, y) • bundleGaussianPolynomial 4
        (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
        (fun k w => B k (p.proj, w) p.2) N u y
      ∃ f f' : ℝ → s.SmoothSpinorL2, ∀ t, 0 < t →
        (∀ y, s.toSpinorSection (f t) y = Q t y) ∧
        (∀ y, s.toSpinorSection (f' t) y = deriv (fun u => Q u y) t) ∧
        HasDerivAt f (f' t) t ∧
        HasDerivAt (fun u => s.spinorL2Embedding (f u))
          (s.spinorL2Embedding (f' t)) t := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ hphase N p
  have hjoint := native_gaussian_joint_regular (s := s) ρ hW η hηsupp B hBsm hphase
  let Q := fun u y => η (p.proj, y) • bundleGaussianPolynomial 4
    (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
    (fun k w => B k (p.proj, w) p.2) N u y
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) ∞
      (fun z : ℝ × M => ((z.1, p), z.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  have hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : ℝ × M => TotalSpace.mk' S z.2 (Q z.1 z.2)) {z | 0 < z.1} := by
    simpa only [Function.comp_def] using! (hjoint N).1.comp
      (s := {z : ℝ × M | 0 < z.1}) hi.contMDiffOn (fun _ hz => hz)
  have hD : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : ℝ × M => TotalSpace.mk' S z.2 (deriv (fun u => Q u z.2) z.1))
      {z | 0 < z.1} := by
    simpa only [Function.comp_def] using! (hjoint N).2.comp
      (s := {z : ℝ × M | 0 < z.1}) hi.contMDiffOn (fun _ hz => hz)
  apply positiveTime_L2_family Q hQ hD
  intro t ht y
  exact ((hasDerivAt_bundleGaussianPolynomial 4
    (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
    (fun k w => B k (p.proj, w) p.2) N y ht).const_smul (η (p.proj, y))).differentiableAt.hasDerivAt

end Smoothability.SpinSpinCCompatibility
