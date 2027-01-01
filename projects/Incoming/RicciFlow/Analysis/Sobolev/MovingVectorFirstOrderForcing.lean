/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingAdjointCoefficients
import RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing
import RicciFlow.Analysis.Sobolev.MovingVectorGradientSpacetime

/-! # Actual common-reference moving first-order forcing -/
noncomputable section
universe uΩ
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual physical forcing, transported to the original reference scalar L2 space. -/
def vectorMetricFamilyFirstOrderForcing
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {J : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B) (t : J) :
    TensorH1Compl q 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
  (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (volumeMeasure_le (g t) q (lt_of_lt_of_le zero_lt_one
      (metricUniformEquivalentOn_symm (hb t t.property)).1)
      (fun x v =>
        ((metricUniformEquivalentOn_symm (hb t t.property)).2 x (mem_univ x) v).2))).comp
    (((compact_vector_first_order_forcing (g t) (Γ t) (A t)).choose_spec.2.choose).comp
      (vectorH1MetricEquiv q (g t) (hb t t.property) (hconn t t.property)).toContinuousLinearMap)

/-- Actual moving forcing with joint continuity, uniform bounds and physical spacetime slices. -/
def movingVectorFirstOrderForcingContract
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {J : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B) : Prop :=
  let R := vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn
  let F := fun t : J => (compact_vector_first_order_forcing (g t) (Γ t) (A t)).choose_spec.2.choose
  let Ht := fun t : J => vectorH1MetricEquiv q (g t) (hb t t.property) (hconn t t.property)
  (Continuous (fun p : J × TensorH1Compl q 1 0 => R p.1 p.2)) ∧
  (∀ (t : J) (u : TensorH1Compl q 1 0),
    (R t u =ᵐ[riemannianVolumeMeasure I M q] F t (Ht t u)) ∧
    (R t u =ᵐ[riemannianVolumeMeasure I M (g t)] F t (Ht t u))) ∧
  ∃ L : ℝ, 1 ≤ L ∧ (∀ t : J, ‖R t‖ ≤ L) ∧
    ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → J), Measurable τ →
      ∀ (u : Ω → TensorH1Compl q 1 0), MemLp u 2 μ →
        MemLp (fun r => R (τ r) (u r)) 2 μ ∧
        ∃! G : Lp ℝ 2 (μ.prod (riemannianVolumeMeasure I M q)),
          StronglyMeasurable (G : Ω × M → ℝ) ∧
          (∀ᵐ r ∂μ,
            ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I M q] R (τ r) (u r)) ∧
            ((fun x => G (r, x)) =ᵐ[riemannianVolumeMeasure I M (g (τ r))]
              F (τ r) (Ht (τ r) (u r)))) ∧
          (∫ p, G p ^ 2 ∂μ.prod (riemannianVolumeMeasure I M q)) =
            ∫ r, ‖R (τ r) (u r)‖ ^ 2 ∂μ ∧
          (∫ p, G p ^ 2 ∂μ.prod (riemannianVolumeMeasure I M q)) ≤
            L ^ 2 * ∫ r, ‖u r‖ ^ 2 ∂μ

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

open private forcing forcing_core contractL2 from
  RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing
open private scalarBack scalarBack_ae volume_le continuous_dense_lipschitz from
  RicciFlow.Analysis.Sobolev.MovingVectorH1Length
open private scalar_family_continuous uniform_lipschitz_memLp from
  RicciFlow.Analysis.Sobolev.MovingVectorGradientNorm
open private scalar_spacetime from RicciFlow.Analysis.Sobolev.MovingVectorGradientSpacetime
open private covariant_pair from RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz

private lemma chosen_forcing_eq (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) :
    (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose = forcing g Γ A := by
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_smoothToTensorH1Compl g 1 0).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  cases U with
  | mk U =>
    exact Lp.ext
      (((compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.1 U).trans
        (forcing_core g Γ A U).symm)

private lemma reference_forcing_eq
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A : ℝ → Core (I := I) (M := M)) {J : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B) (t : J) :
    vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn t =
      (scalarBack q (g t) (hb t t.property)).comp
        ((forcing (g t) (Γ t) (A t)).comp
          (vectorH1MetricEquiv q (g t) (hb t t.property)
            (hconn t t.property)).toContinuousLinearMap) := by
  simp only [vectorMetricFamilyFirstOrderForcing, chosen_forcing_eq]
  rfl

private lemma reference_forcing_ae
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A : ℝ → Core (I := I) (M := M)) {J : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B) (t : J)
    (u : TensorH1Compl q 1 0) :
    vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn t u =ᵐ[
      riemannianVolumeMeasure I M q]
        forcing (g t) (Γ t) (A t)
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hconn t t.property) u) := by
  rw [reference_forcing_eq]
  exact scalarBack_ae q (g t) (hb t t.property) _

private lemma forcing_bound (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) (b₀ b₁ : ℝ) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (h₀ : ∀ x, tensorPointwiseNorm g 1 0 x
      (((2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
        compactTangentTensorEquiv g A).toFun x) ≤ b₀)
    (h₁ : ∀ x, tensorPointwiseNorm g 1 1 x
      ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x) ≤ b₁)
    (u : TensorH1Compl g 1 0) : ‖forcing g Γ A u‖ ≤ (b₀ + 2 * b₁) * ‖u‖ := by
  let T₀ := (2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
    compactTangentTensorEquiv g A
  let T₁ := covGrad g 1 0 (compactTangentTensorEquiv g Γ)
  have hC₀ : ‖contractL2 g 1 0 T₀‖ ≤ b₀ :=
    (compact_tensor_l2_contraction g 1 0 T₀).2.choose_spec.1.2 b₀ hb₀ h₀
  have hC₁ : ‖contractL2 g 1 1 T₁‖ ≤ b₁ :=
    (compact_tensor_l2_contraction g 1 1 T₁).2.choose_spec.1.2 b₁ hb₁ h₁
  have hU₀ := norm_TensorH1ComplToTensorL2_apply_le g 1 0 u
  have hU₁ := tensorCovGradL2Compl_apply_norm_le g 1 0 u
  have hV₀ := (contractL2 g 1 0 T₀).le_of_opNorm_le hC₀
    (TensorH1ComplToTensorL2 g 1 0 u)
  have hV₁ := (contractL2 g 1 1 T₁).le_of_opNorm_le hC₁ (tensorCovGradL2Compl g 1 0 u)
  change ‖contractL2 g 1 0 T₀ (TensorH1ComplToTensorL2 g 1 0 u) -
    (2 : ℝ) • contractL2 g 1 1 T₁ (tensorCovGradL2Compl g 1 0 u)‖ ≤ _
  calc
    _ ≤ ‖contractL2 g 1 0 T₀ (TensorH1ComplToTensorL2 g 1 0 u)‖ +
        ‖(2 : ℝ) • contractL2 g 1 1 T₁ (tensorCovGradL2Compl g 1 0 u)‖ := norm_sub_le _ _
    _ ≤ b₀ * ‖u‖ + 2 * (b₁ * ‖u‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (hV₀.trans (mul_le_mul_of_nonneg_left hU₀ hb₀))
        (mul_le_mul_of_nonneg_left (hV₁.trans (mul_le_mul_of_nonneg_left hU₁ hb₁))
          (by norm_num))
    _ = _ := by ring

private lemma forcing_core_vector (g : SmoothRiemannianMetric I M)
    (Γ A L X : Core (I := I) (M := M))
    (hL : compactTangentTensorEquiv g L =
      vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ)) :
    forcing g Γ A (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩) =ᵐ[
      riemannianVolumeMeasure I M g] fun x =>
        g.inner x ((2 : ℝ) • L.val x - A.val x) (X.val x) -
          2 * (MetricFiberData.hom (tangentMetricData g x).metric
            (tangentMetricData g x).metric).inner
            ((LeviCivita g).toFun Γ.val x).toLinearMap
            ((LeviCivita g).toFun X.val x).toLinearMap := by
  have ht : (2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
      compactTangentTensorEquiv g A = compactTangentTensorEquiv g ((2 : ℝ) • L - A) := by
    rw [← hL, map_sub, map_smul]
  filter_upwards [forcing_core g Γ A (compactTangentTensorEquiv g X)] with x hx
  rw [hx, ht, covariant_pair]
  change tensorInnerPointwise g 1 0 x
    (TensorRSSpace.toModel ((compactTangentTensorEquiv g ((2 : ℝ) • L - A)).toSection x))
    (TensorRSSpace.toModel ((compactTangentTensorEquiv g X).toSection x)) - _ = _
  exact congrArg (fun z => z - 2 * (MetricFiberData.hom
    (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
      ((LeviCivita g).toFun Γ.val x).toLinearMap
      ((LeviCivita g).toFun X.val x).toLinearMap)
    (tensorInnerPointwise_interiorProduct_zero g x (((2 : ℝ) • L - A).val x) (X.val x))

open private covariant_eq_zero_off_support from RicciFlow.Geometry.Measure.VectorDirichletForm

private def vectorPair (g : ℝ → SmoothRiemannianMetric I M)
    (U V : ℝ → Core (I := I) (M := M)) (p : ℝ × M) : ℝ :=
  (g p.1).inner p.2 ((U p.1).val p.2) ((V p.1).val p.2)

private def derivativePair (g : ℝ → SmoothRiemannianMetric I M)
    (U V : ℝ → Core (I := I) (M := M)) (p : ℝ × M) : ℝ :=
  (MetricFiberData.hom (tangentMetricData (g p.1) p.2).metric
    (tangentMetricData (g p.1) p.2).metric).inner
    ((LeviCivita (g p.1)).toFun (U p.1).val p.2).toLinearMap
    ((LeviCivita (g p.1)).toFun (V p.1).val p.2).toLinearMap

omit [SigmaCompactSpace M] in
private lemma moving_pair_continuous
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (U V : ℝ → Core (I := I) (M := M))
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (U p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)))
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (V p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M))) :
    ContinuousOn (vectorPair g U V) (D.regular ×ˢ (univ : Set M)) ∧
    ContinuousOn (derivativePair g U V) (D.regular ×ˢ (univ : Set M)) := by
  constructor
  · intro p hp
    have hn := (D.regular_isOpen.prod isOpen_univ).mem_nhds hp
    have hm := hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1) (x := p.2)
    have ht := ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (E₃ := Bundle.Trivial M ℝ) hm (hU.contMDiffAt hn) (hV.contMDiffAt hn)
    exact ((continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).continuousAt.comp
      ht.continuousAt).continuousWithinAt
  · have hDU := moving_covariant_field_regularity g D hg (fun t => (U t).val) hU
    have hDV := moving_covariant_field_regularity g D hg (fun t => (V t).val) hV
    have hs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : M × ℝ => (p.2, p.1)) ((univ : Set M) ×ˢ D.regular) :=
      contMDiffOn_snd.prodMk contMDiffOn_fst
    exact ((hg.homPair_jointContMDiffOn _ _
      (hDU.comp hs (fun _ h => ⟨h.2, h.1⟩))
      (hDV.comp hs (fun _ h => ⟨h.2, h.1⟩))).comp
        (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ h => ⟨h.2, h.1⟩)).continuousOn

omit [T2Space M] [SigmaCompactSpace M] in
private lemma compact_scalar_bound {D : RealTimeInterval} {J : Set ℝ} {K : Set M}
    (hJ : IsCompact J) (hJD : J ⊆ D.regular) (hK : IsCompact K)
    (f : ℝ × M → ℝ) (hf : ContinuousOn f (D.regular ×ˢ (univ : Set M)))
    (hz : ∀ t ∈ J, ∀ x ∉ K, f (t, x) = 0) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ∈ J, ∀ x, |f (t, x)| ≤ N := by
  obtain ⟨N, hN⟩ := (hJ.prod hK).exists_bound_of_continuousOn
    (hf.mono (prod_mono hJD (subset_univ _)))
  refine ⟨max N 0, le_max_right _ _, fun t ht x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hN (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
  · rw [hz t ht x hx, abs_zero]
    exact le_max_right _ _

omit [SigmaCompactSpace M] in
private lemma moving_coefficient_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) (U : ℝ → Core (I := I) (M := M))
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (U p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)))
    {J : Set ℝ} (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    {K : Set M} (hK : IsCompact K)
    (hUK : ∀ t ∈ J, tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆ K) :
    ∃ b₀ b₁ : ℝ, 0 ≤ b₀ ∧ 0 ≤ b₁ ∧ ∀ t ∈ J, ∀ x,
      tensorPointwiseNorm (g t) 1 0 x ((compactTangentTensorEquiv (g t) (U t)).toFun x) ≤ b₀ ∧
      tensorPointwiseNorm (g t) 1 1 x
        ((covGrad (g t) 1 0 (compactTangentTensorEquiv (g t) (U t))).toFun x) ≤ b₁ := by
  obtain ⟨hn, hd⟩ := moving_pair_continuous g D hg U U hU hU
  obtain ⟨b₀, hb₀, h₀⟩ := compact_scalar_bound hJ hJD hK _ hn (by
    intro t ht x hx
    have hz : (U t).val x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (hUK t ht h))
    simp [vectorPair, hz])
  obtain ⟨b₁, hb₁, h₁⟩ := compact_scalar_bound hJ hJD hK _ hd (by
    intro t ht x hx
    have hz := covariant_eq_zero_off_support (g t) (U t).val
      (fun h => hx (hUK t ht h))
    simp [derivativePair, hz, MetricFiberData.inner])
  refine ⟨Real.sqrt b₀, Real.sqrt b₁, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro t ht x
  constructor
  · apply Real.sqrt_le_sqrt
    change tensorInnerPointwise (g t) 1 0 x
      (TensorRSSpace.toModel ((compactTangentTensorEquiv (g t) (U t)).toSection x))
      (TensorRSSpace.toModel ((compactTangentTensorEquiv (g t) (U t)).toSection x)) ≤ b₀
    exact (tensorInnerPointwise_interiorProduct_zero (g t) x ((U t).val x)
      ((U t).val x)).le.trans ((le_abs_self _).trans (h₀ t ht x))
  · apply Real.sqrt_le_sqrt
    rw [covariant_pair]
    exact (le_abs_self _).trans (h₁ t ht x)

private def coreForcing (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A L : ℝ → Core (I := I) (M := M)) (X : Core (I := I) (M := M))
    (p : ℝ × M) : ℝ :=
  vectorPair g (fun t => (2 : ℝ) • L t - A t) (fun _ => X) p -
    2 * derivativePair g Γ (fun _ => X) p

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma coreForcing_zero
    (g : ℝ → SmoothRiemannianMetric I M) (Γ A L : ℝ → Core (I := I) (M := M))
    (X : Core (I := I) (M := M)) {K : Set M} {t : ℝ}
    (hΓ : tsupport ((Γ t).val : ∀ x, TangentSpace I x) ⊆ K)
    (hA : tsupport ((A t).val : ∀ x, TangentSpace I x) ⊆ K)
    (hL : tsupport ((L t).val : ∀ x, TangentSpace I x) ⊆ K) (x : M) (hx : x ∉ K) :
    coreForcing g Γ A L X (t, x) = 0 := by
  have hAz : (A t).val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hA h))
  have hLz : (L t).val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hL h))
  have hDz := covariant_eq_zero_off_support (g t) (Γ t).val (fun h => hx (hΓ h))
  change (g t).inner x ((2 : ℝ) • (L t).val x - (A t).val x) (X.val x) - _ = 0
  simp [derivativePair, hAz, hLz, hDz, MetricFiberData.inner]

private lemma reference_forcing_lipschitz
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A : ℝ → Core (I := I) (M := M)) {J : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B)
    (b₀ b₁ : ℝ) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (h₀ : ∀ t ∈ J, ∀ x, tensorPointwiseNorm (g t) 1 0 x
      (((2 : ℝ) • vectorWeakConnectionCoreOutput (g t) (compactTangentTensorEquiv (g t) (Γ t)) -
        compactTangentTensorEquiv (g t) (A t)).toFun x) ≤ b₀)
    (h₁ : ∀ t ∈ J, ∀ x, tensorPointwiseNorm (g t) 1 1 x
      ((covGrad (g t) 1 0 (compactTangentTensorEquiv (g t) (Γ t))).toFun x) ≤ b₁) :
    ∃ k : ℝ≥0, ∀ t : J,
      LipschitzWith k (vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn t) := by
  let V := ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E))
  let a := max (V.toReal ^ (1 / (2 : ℝ≥0∞)).toReal) 0
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  let b := |Q| + 1
  have ha : 0 ≤ a := le_max_right _ _
  have hbpos : 0 ≤ b := by dsimp only [b]; positivity
  have hcpos : 0 ≤ b₀ + 2 * b₁ := by positivity
  refine ⟨⟨a * ((b₀ + 2 * b₁) * b), by positivity⟩, ?_⟩
  intro t
  let Ht := vectorH1MetricEquiv q (g t) (hb t t.property) (hconn t t.property)
  let S := scalarBack q (g t) (hb t t.property)
  have hSb : ‖S‖ ≤ a := (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.ofReal_ne_top
    (volume_le (g t) q (metricUniformEquivalentOn_symm (hb t t.property)))).trans
      (le_max_left _ _)
  have hHt (v : TensorH1Compl q 1 0) : ‖Ht v‖ ≤ b * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbpos (norm_nonneg _))).mp
    rw [mul_pow]
    have hh := (vectorH1MetricEquiv_norm_sq_le q (g t) (hb t t.property)
      (hconn t t.property)).1 v
    have hc : Q ≤ b ^ 2 := by
      dsimp only [b]
      nlinarith only [le_abs_self Q, abs_nonneg Q, sq_nonneg |Q|]
    exact hh.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, ← map_sub, reference_forcing_eq]
  change ‖S (forcing (g t) (Γ t) (A t) (Ht (u - v)))‖ ≤ _
  calc
    _ ≤ a * ‖forcing (g t) (Γ t) (A t) (Ht (u - v))‖ := S.le_of_opNorm_le hSb _
    _ ≤ a * ((b₀ + 2 * b₁) * (b * ‖u - v‖)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      exact (forcing_bound (g t) (Γ t) (A t) b₀ b₁ hb₀ hb₁
        (h₀ t t.property) (h₁ t t.property) _).trans
          (mul_le_mul_of_nonneg_left (hHt _) hcpos)
    _ = (a * ((b₀ + 2 * b₁) * b)) * dist u v := by rw [dist_eq_norm]; ring

private lemma reference_core_ae
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A L : ℝ → Core (I := I) (M := M))
    (hL : ∀ t, compactTangentTensorEquiv (g t) (L t) =
      vectorWeakConnectionCoreOutput (g t) (compactTangentTensorEquiv (g t) (Γ t)))
    {J : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B)
    (X : Core (I := I) (M := M)) (t : J) :
    vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn t
      (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =ᵐ[
        riemannianVolumeMeasure I M q] fun x => coreForcing g Γ A L X (t, x) := by
  have h := reference_forcing_ae q g Γ A hb hconn t
    (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩)
  have ht := vectorH1MetricEquiv_tangent q (g t) (hb t t.property) (hconn t t.property) X
  change vectorH1MetricEquiv q (g t) (hb t t.property) (hconn t t.property)
    (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =
      smoothToTensorH1Compl (g t) 1 0 ⟨compactTangentTensorEquiv (g t) X⟩ at ht
  rw [ht] at h
  exact h.trans ((Measure.absolutelyContinuous_of_le_smul
    (volume_le (g t) q (metricUniformEquivalentOn_symm (hb t t.property)))).ae_eq
      (forcing_core_vector (g t) (Γ t) (A t) (L t) X (hL t)))

private lemma reference_core_continuous
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A L : ℝ → Core (I := I) (M := M))
    (hL : ∀ t, compactTangentTensorEquiv (g t) (L t) =
      vectorWeakConnectionCoreOutput (g t) (compactTangentTensorEquiv (g t) (Γ t)))
    {D : RealTimeInterval} {J : Set ℝ} {K : Set M} {C B : ℝ}
    (hJ : IsCompact J) (hJD : J ⊆ D.regular) (hK : IsCompact K)
    (hΓK : ∀ t ∈ J, tsupport ((Γ t).val : ∀ x, TangentSpace I x) ⊆ K)
    (hAK : ∀ t ∈ J, tsupport ((A t).val : ∀ x, TangentSpace I x) ⊆ K)
    (hLK : ∀ t ∈ J, tsupport ((L t).val : ∀ x, TangentSpace I x) ⊆ K)
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B)
    (X : Core (I := I) (M := M))
    (hc : ContinuousOn (coreForcing g Γ A L X) (D.regular ×ˢ (univ : Set M))) :
    Continuous (fun t : J => vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn t
      (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) q
  have hz (t) (ht : t ∈ J) (x) (hx : x ∉ K) :=
    coreForcing_zero g Γ A L X (hΓK t ht) (hAK t ht) (hLK t ht) x hx
  obtain ⟨N, hN, hbound⟩ := compact_scalar_bound hJ hJD hK _ hc hz
  apply scalar_family_continuous (riemannianVolumeMeasure I M q) _
    (fun t x => coreForcing g Γ A L X (t, x))
    (reference_core_ae q g Γ A L hL hb hconn X) ?_
    (K.indicator (fun _ => 4 * N ^ 2)) ?_ ?_
  · intro x
    exact hc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨hJD t.property, mem_univ x⟩)
  · exact (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const (hK.measure_lt_top.ne))
  · intro s t x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hs := abs_le.mp (hbound s s.property x)
      have ht := abs_le.mp (hbound t t.property x)
      have hd : |coreForcing g Γ A L X (s, x) - coreForcing g Γ A L X (t, x)| ≤ 2 * N :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith only [sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * N) |>.mpr hd,
        sq_abs (coreForcing g Γ A L X (s, x) - coreForcing g Γ A L X (t, x))]
    · rw [indicator_of_notMem hx, hz s s.property x hx, hz t t.property x hx]
      norm_num

/-- Construct actual moving forcing on one reference carrier with uniform slab bounds. -/
theorem moving_vector_first_order_forcing
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (hg : MetricFamilySmoothOn D g)
    (Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hΓ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (Γ p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)))
    (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (A p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)))
    (J : Set ℝ) (hJ : IsCompact J) (hJD : J ⊆ D.regular)
    (K : Set M) (hK : IsCompact K)
    (hΓK : ∀ t ∈ J, tsupport ((Γ t).val : ∀ x, TangentSpace I x) ⊆ K)
    (hAK : ∀ t ∈ J, tsupport ((A t).val : ∀ x, TangentSpace I x) ⊆ K)
    (C B : ℝ) (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B) :
    movingVectorFirstOrderForcingContract.{uΩ, _, _, _} q g Γ A hb hconn := by
  obtain ⟨L, hLc, _, hLs, hL, _⟩ := compact_moving_vector_rough g D hg Γ hΓ
  let W : ℝ → Core (I := I) (M := M) := fun t => (2 : ℝ) • L t - A t
  have hW : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, (W p.1).val p.2⟩ : TangentBundle I M))
      (D.regular ×ˢ (univ : Set M)) := by
    apply (((contMDiffOn_const (c := (2 : ℝ))).smul_bundle hL).add_bundle
      ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hA)).congr
    intro p _
    congr 1
    change (2 : ℝ) • (L p.1).val p.2 - (A p.1).val p.2 = _
    simp only [neg_one_smul, sub_eq_add_neg]
  have hLK (t) (ht : t ∈ J) := (hLs t).trans (hΓK t ht)
  have hWK (t) (ht : t ∈ J) : tsupport ((W t).val : ∀ x, TangentSpace I x) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    have hzL : (L t).val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hLK t ht h))
    have hzA : (A t).val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hAK t ht h))
    apply hx
    change (2 : ℝ) • (L t).val x - (A t).val x = 0
    rw [hzL, hzA, smul_zero, sub_zero]
  obtain ⟨b₀, _, hb₀, _, h₀⟩ := moving_coefficient_bounds g D hg W hW hJ hJD hK hWK
  obtain ⟨_, b₁, _, hb₁, h₁⟩ := moving_coefficient_bounds g D hg Γ hΓ hJ hJD hK hΓK
  obtain ⟨k, hk⟩ := reference_forcing_lipschitz q g Γ A hb hconn b₀ b₁ hb₀ hb₁
    (fun t ht x => by
      have he : (2 : ℝ) • vectorWeakConnectionCoreOutput (g t)
          (compactTangentTensorEquiv (g t) (Γ t)) - compactTangentTensorEquiv (g t) (A t) =
            compactTangentTensorEquiv (g t) (W t) := by
        rw [← hLc t, map_sub, map_smul]
      rw [he]
      exact (h₀ t ht x).1)
    (fun t ht x => (h₁ t ht x).2)
  let R := vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn
  have hc : Continuous (fun p : J × TensorH1Compl q 1 0 => R p.1 p.2) := by
    apply continuous_dense_lipschitz _ hk _ (denseRange_compactTangentTensorH1 q)
    intro X
    apply reference_core_continuous q g Γ A L hLc hJ hJD hK hΓK hAK hLK hb hconn X
    have hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, X.val p.2⟩ : TangentBundle I M))
        (D.regular ×ˢ (univ : Set M)) :=
      (X.val.contMDiff.comp contMDiff_snd).contMDiffOn
    exact (moving_pair_continuous g D hg W (fun _ => X) hW hX).1.sub
      (continuousOn_const.mul (moving_pair_continuous g D hg Γ (fun _ => X) hΓ hX).2)
  obtain ⟨N, hN, hNb, htime⟩ := uniform_lipschitz_memLp (fun t u => R t u) hc k hk
    (fun t => (R t).map_zero)
  have hs (t : J) (u : TensorH1Compl q 1 0) :
      R t u =ᵐ[riemannianVolumeMeasure I M q]
        (compact_vector_first_order_forcing (g t) (Γ t) (A t)).choose_spec.2.choose
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hconn t t.property) u) := by
    rw [chosen_forcing_eq]
    exact reference_forcing_ae q g Γ A hb hconn t u
  refine ⟨hc, fun t u => ⟨hs t u, ?_⟩, (N : ℝ), ?_, ?_, ?_⟩
  · exact (Measure.absolutelyContinuous_of_le_smul
      (volume_le q (g t) (hb t t.property))).ae_eq (hs t u)
  · exact_mod_cast hN
  · intro t
    exact (R t).opNorm_le_bound N.coe_nonneg (hNb t).2
  · intro Ω _ μ τ hτ u hu
    let : SigmaFinite (riemannianVolumeMeasure I M q) := riemannianVolumeMeasure_sigmaFinite q
    obtain ⟨hRu, hbound⟩ := htime μ τ hτ u hu
    obtain ⟨G, hGs, he⟩ := scalar_spacetime μ (riemannianVolumeMeasure I M q)
      (fun r => R (τ r) (u r)) hRu
    refine ⟨hRu, G, ⟨Lp.stronglyMeasurable G, ?_, he, he.le.trans hbound⟩, ?_⟩
    · filter_upwards [hGs] with r hr
      refine ⟨hr, ?_⟩
      exact (Measure.absolutelyContinuous_of_le_smul
        (volume_le q (g (τ r)) (hb (τ r) (τ r).property))).ae_eq (hr.trans (hs (τ r) (u r)))
    · intro G' hG'
      apply Lp.ext_curry
      filter_upwards [hG'.2.1, hGs] with r hr hrg
      exact hr.1.trans hrg.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
