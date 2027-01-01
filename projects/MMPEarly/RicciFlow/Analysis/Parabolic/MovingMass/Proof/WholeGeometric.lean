/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.Inverse
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.ReverseVectorDerivative
import RicciFlow.Analysis.Parabolic.MovingMass.WholeMassMultiplier

/-! Physical pairing, coercivity and time dependence on the original native spaces. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance nativeDomainComplete (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    CompleteSpace (nativeDomainL2 h Ω 0 1) := by
  rw [nativeDomainL2_eq_closedCoreRange]
  infer_instance


/-- The physical core pairing is the actual completion inner product. -/
theorem nativeCore_inner (h : SmoothRiemannianMetric I M) (u v : SmoothCcTensor h 0 1) :
    inner ℝ (u : TensorL2 0 1 h) (v : TensorL2 0 1 h) =
      ∫ x, covPair h x (nativeCoreCovector h u x) (nativeCoreCovector h v x)
        ∂riemannianVolumeMeasure I M h := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => nativeTensorInner_covPair h x _ _

omit [SigmaCompactSpace M] in
/-- Native compact tensors give the original smooth compact physical tests. -/
theorem nativeCore_compactSmooth (h : SmoothRiemannianMetric I M)
    (u : SmoothCcTensor h 0 1) : CompactSmoothCovector (nativeCoreCovector h u) := by
  refine ⟨smooth_nativeCoreCovector h u, covectorSupport (nativeCoreCovector h u), ?_, ?_⟩
  · rw [nativeCovector_support]
    exact u.hasCompactSupport
  · intro x hx
    by_contra hn
    exact hx (subset_closure hn)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The same native support is used in the physical mass statement. -/
theorem nativeCore_support_eq (h : SmoothRiemannianMetric I M) (u : SmoothCcTensor h 0 1) :
    covectorSupport (nativeCoreCovector h u) = closure {x | u.toSection x ≠ 0} := by
  rw [nativeCovector_support, nativeCore_tsupport]

/-- The actual forward coefficient produces the integral with its exact physical density. -/
theorem l2Action_inner_core (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h g Ω A) (u v : interiorCore h Ω 0 1) :
    inner ℝ (A (nativeInteriorL2Map h Ω u)) (nativeInteriorL2Map h Ω v) =
      ∫ x, density h g x * covPair g x (nativeCoreCovector h u.val x)
        (nativeCoreCovector h v.val x) ∂riemannianVolumeMeasure I M h := by
  rw [l2Action_core h g Ω A hA]
  change inner ℝ (coreMultiply h h g u.val : TensorL2 0 1 h) (v.val : TensorL2 0 1 h) = _
  rw [nativeCore_inner]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [coreMultiply_apply, covCoefficient_pair]

/-- Original physical volume and original domain, with no replacement measure. -/
theorem l2Action_physical_mass {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (h : SmoothRiemannianMetric I M)
    (Ω : Set M) (t : ℝ)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h (S.base.metric t) Ω A) (u v : interiorCore h Ω 0 1) :
    inner ℝ (A (nativeInteriorL2Map h Ω u)) (nativeInteriorL2Map h Ω v) =
      covectorMass S Ω t (nativeCoreCovector h u.val) (nativeCoreCovector h v.val) := by
  rw [l2Action_inner_core h (S.base.metric t) Ω A hA]
  unfold covectorMass
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  · exact (integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul h
      (S.base.metric t) _).symm
  · have hz : nativeCoreCovector h u.val x = 0 := by
      by_contra hn
      exact hx (u.property (by rw [← nativeCore_support_eq]; exact subset_closure hn))
    rw [hz, covPair_eq_sharp]
    simp only [ContinuousLinearMap.toLinearMap_zero, metricSharp, map_zero, zero_apply]

/-- The mass realization is symmetric on its entire actual L² completion. -/
theorem l2Action_symmetric (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h g Ω A) :
    ∀ f q, inner ℝ (A f) q = inner ℝ f (A q) := by
  apply symmetric_of_core (nativeInteriorL2Map h Ω) (nativeInteriorL2Map_dense h Ω)
    A.toContinuousLinearMap
  intro u v
  change inner ℝ (A (nativeInteriorL2Map h Ω u)) (nativeInteriorL2Map h Ω v) = _
  change inner ℝ (A (nativeInteriorL2Map h Ω u)) (nativeInteriorL2Map h Ω v) =
    inner ℝ (nativeInteriorL2Map h Ω u) (A (nativeInteriorL2Map h Ω v))
  rw [real_inner_comm (A (nativeInteriorL2Map h Ω v)), l2Action_inner_core h g Ω A hA,
    l2Action_inner_core h g Ω A hA]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [covPair_eq_sharp, covPair_eq_sharp, g.symm]

omit [T2Space M] [SigmaCompactSpace M] in
/-- Upper metric comparison gives the correctly reversed lower cometric comparison. -/
theorem covPair_lower_of_metric_upper (h g : SmoothRiemannianMetric I M) (x : M)
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ v : TangentSpace I x, g.inner x v v ≤ C * h.inner x v v)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    C⁻¹ * covPair h x α α ≤ covPair g x α α := by
  let v := metricSharp h x α.toLinearMap
  let w := metricSharp g x α.toLinearMap
  have hh : h.inner x v v = covPair h x α α := (covPair_eq_sharp h x α α).symm
  have hg : g.inner x w w = covPair g x α α := (covPair_eq_sharp g x α α).symm
  have he : g.inner x w v = covPair h x α α :=
    (inner_metricSharp g x α.toLinearMap v).trans
      ((inner_metricSharp h x α.toLinearMap v).symm.trans hh)
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x w v
  rw [he, hg] at hcs
  have hbound := mul_le_mul_of_nonneg_left (hc v) (covPair_nonneg g x α)
  rw [hh] at hbound
  have hnonneg := covPair_nonneg h x α
  have hmain : covPair h x α α ≤ C * covPair g x α α := by
    by_cases hz : covPair h x α α = 0
    · rw [hz]
      exact mul_nonneg hC.le (covPair_nonneg g x α)
    · have hp := lt_of_le_of_ne hnonneg (Ne.symm hz)
      apply le_of_mul_le_mul_right (a0 := hp)
      nlinarith [hcs.trans hbound]
  exact (inv_mul_le_iff₀ hC).mpr hmain

/-- A produced physical lower bound extends from the real core to its actual completion. -/
theorem l2Action_coercive (h g : SmoothRiemannianMetric I M) (Ω : Set M)
    (A : nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : L2Action h g Ω A) (k : ℝ)
    (hk : ∀ x ∈ closure Ω, ∀ α,
      k * covPair h x α α ≤ covPair h x (covCoefficient h g x α) α) :
    ∀ f, k * ‖f‖ ^ 2 ≤ inner ℝ (A f) f := by
  apply coercive_of_core (nativeInteriorL2Map h Ω) (nativeInteriorL2Map_dense h Ω)
    A.toContinuousLinearMap k
  intro u
  change k * ‖(u.val : TensorL2 0 1 h)‖ ^ 2 ≤
    inner ℝ (A (nativeInteriorL2Map h Ω u)) (nativeInteriorL2Map h Ω u)
  rw [l2Action_core h g Ω A hA]
  change k * ‖(u.val : TensorL2 0 1 h)‖ ^ 2 ≤
    inner ℝ (coreMultiply h h g u.val : TensorL2 0 1 h) (u.val : TensorL2 0 1 h)
  rw [nativeCore_norm_sq, nativeCore_inner, ← integral_const_mul]
  apply integral_mono ((nativeCore_covPair_integrable h u.val u.val).const_mul k)
    (nativeCore_covPair_integrable h _ u.val)
  intro x
  dsimp only
  rw [coreMultiply_apply]
  by_cases hx : x ∈ closure Ω
  · exact hk x hx _
  · have hz : nativeCoreCovector h u.val x = 0 := by
      by_contra hn
      exact hx (subset_closure (u.property
        (by rw [← nativeCore_support_eq]; exact subset_closure hn)))
    rw [hz]
    simp [covCoefficient, covPair_eq_sharp, metricSharp]

omit [SigmaCompactSpace M] in
/-- The actual geometric coefficient as a native smooth endomorphism section. -/
def smoothCovCoefficient (h g : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))⟯ :=
  ⟨covCoefficientCLM h g, covCoefficientCLM_smooth h g⟩

/-- The derivative section on regular time, with an arbitrary zero value outside that domain. -/
def geometricDotSection {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) (t : ℝ) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))⟯ :=
  by
    classical
    exact if ht : t ∈ D.regular then
      coefficientDerivativeSection (fun r => smoothCovCoefficient h (S.base.metric r))
        D.regular_isOpen (covCoefficient_family_smooth S hS h) ht
    else 0

/-- The derivative acts in precisely the same native physical L² space. -/
def geometricMassDerivative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) (Ω : Set M) (t : ℝ) :
    nativeDomainL2 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1 :=
  nativeCoefficient h (geometricDotSection S hS h t) (geometricDotSection S hS h t).contMDiff Ω

/-- Every actual mass realization has the produced derivative in operator norm. -/
theorem massFamily_hasDerivAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) (Ω : Set M) (hΩ : IsCompact (closure Ω))
    (A : ℝ → nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : ∀ r, L2Action h (S.base.metric r) Ω (A r)) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun r => (A r).toContinuousLinearMap)
      (geometricMassDerivative S hS h Ω t) t := by
  have he : (fun r => (A r).toContinuousLinearMap) =
      fun r => coefficientL2Linear h Ω hΩ (smoothCovCoefficient h (S.base.metric r)) :=
    funext fun r => l2Action_eq_coefficient h (S.base.metric r) Ω hΩ (A r) (hA r)
  rw [he]
  simp only [geometricMassDerivative, geometricDotSection, dite_eq_left ht]
  exact coefficientL2_hasDerivAt h (fun r => smoothCovCoefficient h (S.base.metric r))
      D.regular_isOpen (covCoefficient_family_smooth S hS h) Ω hΩ ht

private local instance dualNorm (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
private local instance dualSpace (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
private local instance homNorm (x : M) :
    NormedAddCommGroup ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))
private local instance homSpace (x : M) :
    NormedSpace ℝ ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))

/-- Compact geometry produces the uniform operator bound for the true time derivative. -/
theorem geometricMassDerivative_uniform {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) (Ω : Set M) (hΩ : IsCompact (closure Ω))
    {a b : ℝ} (hreg : Icc a b ⊆ D.regular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ‖geometricMassDerivative S hS h Ω t‖ ≤ C := by
  have hd := (covCoefficientDotCLM_smooth S hS h).continuousOn.mono
    (prod_mono hreg (subset_univ (closure Ω)))
  obtain ⟨C, hC, hb⟩ := compact_physical_covector_bound h (isCompact_Icc.prod hΩ)
    (fun p : ℝ × M => deriv (fun r => covCoefficientCLM h (S.base.metric r) p.2) p.1) hd
  refine ⟨C, hC, ?_⟩
  intro t ht
  apply nativeCoefficient_norm h _ _ Ω hC
  intro x hx α
  simpa only [geometricDotSection, dite_eq_left (hreg ht), coefficientDerivativeSection,
    smoothCovCoefficient, ContMDiffSection.coeFn_mk] using hb (t, x) ⟨ht, hx⟩ α

/-- The operator derivative has exactly the original Ricci-minus-scalar physical pairing. -/
theorem massFamily_derivative_pair [I.Boundaryless] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) (Ω : Set M) (hΩo : IsOpen Ω)
    (hΩ : IsCompact (closure Ω))
    (A : ℝ → nativeDomainL2 h Ω 0 1 ≃L[ℝ] nativeDomainL2 h Ω 0 1)
    (hA : ∀ r, L2Action h (S.base.metric r) Ω (A r)) {t : ℝ} (ht : t ∈ D.regular)
    (u v : interiorCore h Ω 0 1) :
    inner ℝ (geometricMassDerivative S hS h Ω t (nativeInteriorL2Map h Ω u))
        (nativeInteriorL2Map h Ω v) =
      covectorMassDot S Ω t (nativeCoreCovector h u.val) (nativeCoreCovector h v.val) := by
  have hd := coefficient_derivative_pair (massFamily_hasDerivAt S hS h Ω hΩ A hA ht)
    (nativeInteriorL2Map h Ω u) (nativeInteriorL2Map h Ω v)
  have he : (fun r => inner ℝ (A r (nativeInteriorL2Map h Ω u))
      (nativeInteriorL2Map h Ω v)) =
      fun r => covectorMass S Ω r (nativeCoreCovector h u.val) (nativeCoreCovector h v.val) :=
    funext fun r => l2Action_physical_mass S h Ω r (A r) (hA r) u v
  change HasDerivAt (fun r => inner ℝ (A r (nativeInteriorL2Map h Ω u))
    (nativeInteriorL2Map h Ω v)) _ t at hd
  rw [he] at hd
  exact hd.unique (covectorMassContract S hS Ω hΩo hΩ
    (nativeCoreCovector h u.val) (nativeCoreCovector h v.val)
    (nativeCore_compactSmooth h u.val) (nativeCore_compactSmooth h v.val)
    (by rw [nativeCore_support_eq]; exact u.property)
    (by rw [nativeCore_support_eq]; exact v.property) t ht)

/-- The entire moving physical mass and H¹ multiplier is produced from the original geometry. -/
theorem covectorMassMultiplierContract [I.Boundaryless] {D : RealTimeInterval} :
    CovectorMassMultiplierContract (I := I) (M := M) (D := D) := by
  classical
  intro S hS Ω hΩo hΩ a b hab hreg ι hι
  let h := S.base.metric a
  choose A A1 hAf hAi hI hIi using
    (fun r : ℝ => h10Multiplier h (S.base.metric r) Ω hΩo hΩ ι hι)
  obtain ⟨Cf, hCf, hf⟩ := compactCoefficientContract S hS a b hab.le hreg (closure Ω) hΩ
  obtain ⟨Cm, hCm, hm⟩ := compactMetric_source_candidate S hS a b hab.le hreg (closure Ω) hΩ
  obtain ⟨Cd, hCd, hd⟩ := geometricMassDerivative_uniform S hS h Ω hΩ hreg
  let R := Real.sqrt (Cf ^ 2 + Cf ^ 2)
  let C := 1 + Cf + R + Cd + Cm * Cf
  have hCfnn : 0 ≤ Cf := zero_le_one.trans hCf
  have hCmnn : 0 ≤ Cm := zero_le_one.trans hCm
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hprod : 0 ≤ Cm * Cf := mul_nonneg hCmnn hCfnn
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCfC : Cf ≤ C := by dsimp [C]; linarith
  have hRC : R ≤ C := by dsimp [C]; linarith
  have hCdC : Cd ≤ C := by dsimp [C]; linarith
  have hprodC : Cm * Cf ≤ C := by dsimp [C]; linarith
  refine ⟨A, A1, geometricMassDerivative S hS h Ω, C, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ v
    exact hI t v
  · intro t ht
    have htF := hf t ht
    exact ⟨(l2Action_norm h (S.base.metric t) Ω (A t) (hAf t) hCfnn htF.1).trans hCfC,
      (l2InverseAction_norm h (S.base.metric t) Ω (A t) (hAi t) hCfnn htF.2.1).trans hCfC,
      (h10Action_norm h (S.base.metric t) Ω ι hι (A t) (A1 t) (hAf t) (hI t)
        hCfnn htF.1 htF.2.2.1).trans hRC,
      (h10InverseAction_norm h (S.base.metric t) Ω ι hι (A t) (A1 t) (hAi t) (hIi t)
        hCfnn htF.2.1 htF.2.2.2.1).trans hRC,
      (hd t ht).trans hCdC⟩
  · intro t ht
    exact massFamily_hasDerivAt S hS h Ω hΩ A hAf (hreg ht)
  · intro t _
    exact l2Action_symmetric h (S.base.metric t) Ω (A t) (hAf t)
  · intro t ht
    apply l2Action_coercive h (S.base.metric t) Ω (A t) (hAf t) (C⁻¹)
    intro x hx α
    have hcmp := covPair_lower_of_metric_upper h (S.base.metric t) x
      (lt_of_lt_of_le zero_lt_one hCm) (fun v => (hm t ht x hx v).2) α
    have hrho := (hf t ht).2.2.2.2 x hx
    have hinv : C⁻¹ ≤ (Cm * Cf)⁻¹ :=
      inv_anti₀ (mul_pos (lt_of_lt_of_le zero_lt_one hCm)
        (lt_of_lt_of_le zero_lt_one hCf)) hprodC
    rw [covCoefficient_pair]
    calc
      C⁻¹ * covPair h x α α ≤ (Cm * Cf)⁻¹ * covPair h x α α :=
        mul_le_mul_of_nonneg_right hinv (covPair_nonneg h x α)
      _ = Cf⁻¹ * (Cm⁻¹ * covPair h x α α) := by rw [mul_inv_rev]; ring
      _ ≤ density h (S.base.metric t) x * covPair (S.base.metric t) x α α :=
        mul_le_mul hrho.1 hcmp (mul_nonneg (inv_nonneg.mpr hCmnn) (covPair_nonneg h x α))
          (density_positive h (S.base.metric t) x).le
  · intro t ht u v hu hv f q hfu hqv
    have heF : f = nativeInteriorL2Map h Ω ⟨u, hu⟩ := Subtype.ext hfu
    have heQ : q = nativeInteriorL2Map h Ω ⟨v, hv⟩ := Subtype.ext hqv
    rw [heF, heQ]
    exact ⟨l2Action_physical_mass S h Ω t (A t) (hAf t) ⟨u, hu⟩ ⟨v, hv⟩,
      massFamily_derivative_pair S hS h Ω hΩo hΩ A hAf (hreg ht) ⟨u, hu⟩ ⟨v, hv⟩⟩

/-- All four original physical statements, with their complete original telescope. -/
theorem originalFamily [I.Boundaryless] {D : RealTimeInterval} :
    OriginalFamily (I := I) (M := M) (D := D) :=
  ⟨covectorMassContract, vectorMassContract, compactMetric_source_candidate,
    covectorMassMultiplierContract⟩

/-- The entire approved native family is closed over the original geometry and completions. -/
theorem wholeFamily [I.Boundaryless] {D : RealTimeInterval} :
    WholeFamily (I := I) (M := M) (D := D) :=
  ⟨originalFamily, fiber_source_candidate, smoothAction_source_candidate,
    derivativeFamily, reversedDerivativeFamily, compactCoefficientContract,
    covectorCore_source_candidate, l2Multiplier, h10Multiplier,
    covectorMassMultiplierContract, uniformRemainderContract⟩

/-- Full context quantification keeps every original model, topology and geometric assumption. -/
theorem fullGeometricFamily : FullGeometricFamily.{uE, uH, uM} := by
  intro E _ _ _ H _ I _ M _ _ _ _ _ D
  exact wholeFamily (I := I) (M := M) (D := D)

end Pro.MovingMass
