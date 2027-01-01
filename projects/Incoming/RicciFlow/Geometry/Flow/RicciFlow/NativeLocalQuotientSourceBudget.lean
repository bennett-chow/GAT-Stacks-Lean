/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalQuotientEndpointBudget

/-! # Joint local budget from the actual terminal test -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Local mass and action are bounded by the actual weighted terminal-test energy.
Endpoint values use native L2 evolution; only the time representative lies in H1. -/
def nativeLocalQuotientSourceBudgetContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (V : TopologicalSpace.Opens M) (χ θ : M → ℝ)
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) : Prop :=
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let q := S.family.metric c
  let qV := q.restrictOpen V
  let ν := timeMeasure T
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  let ψ := fun (t : Icc (0 : ℝ) T) x => χ x / k (c - t) x
  let RV := (exists_unique_native_vector_open_L2_restriction q V).choose
  ∃ FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT,
    ∃ Aφ : ℝ, ∃ hAφ : 0 ≤ Aφ,
      ∃ haφ : ∀ r ∈ Icc (c - T) c, ∀ x, |θ x * k r x| ≤ Aφ,
      let g := fun r => (S.family.metric r).restrictOpen V
      let w := fun r (x : V) => θ x * k r x
      let hw := fun r (_hr : r ∈ Icc (c - T) c) =>
        (hθ.mul (k r).contMDiff).comp contMDiff_subtype_val
      let B := vectorMetricFamilyWeightedEnergy qV g FV.metricBound FV.connectionBound
        w hw Aφ hAφ (fun r hr x => haφ r hr x)
      ∀ (A : ℝ) (hA : 0 ≤ A)
        (hs : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (ψ t)) (ha : ∀ t x, |ψ t x| ≤ A)
        (U : TopologicalSpace.Opens M) (_hVU : V ≤ U)
        (_hU : IsCompact (closure (U : Set M))),
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let qU := q.restrictOpen U
      let EU := (exists_unique_native_vector_open_extension q U).choose
      ∀ (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
        (Z : ∀ x : M, TangentSpace I x)
        (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
          (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
        (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
        let Mult :=
          (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
        ∀ (b : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
          (_hb : b =ᵐ[riemannianVolumeMeasure I U qU] fun x : U => k c (x : M))
          (Y : timeL2 (TensorH1Compl qV 1 0) T),
          ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[ν]
            fun r => RV (vectorL2Mul q (ψ (pt r)) (hs (pt r)) A hA (ha (pt r))
              (EU (F.vectorL2 (Mult b) (pt r))))) →
          let value := fun t : Icc (0 : ℝ) T =>
            RV (vectorL2Mul q (ψ t) (hs t) A hA (ha t) (EU (F.vectorL2 (Mult b) t)))
          let physical := fun t : Icc (0 : ℝ) T =>
            vectorL2MetricEquiv qV (g (c - t))
              (FV.metricBound (c - t)
                ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) (value t)
          let mass := fun t : Icc (0 : ℝ) T =>
            ⟪vectorL2Mul (g (c - t)) (w (c - t))
                (hw (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
                Aφ hAφ (fun x => haφ (c - t)
                  ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x)
                (physical t), physical t⟫_ℝ
          Integrable (fun r => B (pr r) (Y r) (Y r)) ν ∧
          ∀ t : Icc (0 : ℝ) T,
            0 ≤ mass t ∧ 0 ≤ (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ∧
            mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), B (pr r) (Y r) (Y r)) ≤
              ∫ x : U, k c (x : M) * q.inner x (Z x) (Z x)
                ∂riemannianVolumeMeasure I U qU

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma measurable_test_energy (q : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M))) :
    Measurable (fun x => q.inner x (Z x) (Z x)) := by
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    q.toContinuousRiemannianMetric
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  have hh : Continuous (fun p : TangentBundle I M => q.inner p.proj p.2 p.2) :=
    Continuous.inner_bundle (F := E) (B := M) (E := TangentSpace I)
      (b := fun p : TangentBundle I M => p.proj)
      (v := fun p => p.2) (w := fun p => p.2) continuous_id continuous_id
  let : MeasurableSpace (TangentBundle I M) := borel _
  let : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  exact hh.measurable.comp hZ

omit [I.Boundaryless] in
open private inverse_multiplier from RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource in
private lemma native_source_energy (g : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |(k x)⁻¹| ≤ B)
    (Z : ∀ x : M, TangentSpace I x)
    (henergy : Integrable (fun x => k x * g.inner x (Z x) (Z x))
      (riemannianVolumeMeasure I M g)) (u : TensorL2 1 0 g)
    (hu : ∀ V : compactlySupportedSmoothTangentSections (I := I) (M := M),
      Integrable (fun x => k x * g.inner x (Z x) (V.val x))
        (riemannianVolumeMeasure I M g) ∧
      ⟪u, (compactTangentTensorEquiv g V : TensorL2 1 0 g)⟫_ℝ =
        ∫ x, k x * g.inner x (Z x) (V.val x) ∂riemannianVolumeMeasure I M g) :
    let L := vectorL2Mul g (fun x => (k x)⁻¹)
      (k.contMDiff.inv₀ (fun x => (hpos x).ne')) B hB hb
    ⟪L u, u⟫_ℝ ≤ ∫ x, k x * g.inner x (Z x) (Z x)
      ∂riemannianVolumeMeasure I M g := by
  intro L
  let K := vectorL2Mul g k k.contMDiff A hA ha
  have hquad (v : TensorL2 1 0 g) :
      2 * ⟪u, v⟫_ℝ - ⟪K v, v⟫_ℝ ≤
        ∫ x, k x * g.inner x (Z x) (Z x) ∂riemannianVolumeMeasure I M g := by
    refine (denseRange_compactTangentTensorL2 g).induction_on v
      (isClosed_le (by fun_prop) continuous_const) ?_
    intro V
    obtain ⟨hi, he⟩ := hu V
    obtain ⟨hj, hje⟩ := vectorL2Mul_pairing_core g k k.contMDiff A hA ha V V
    have hp (x : M) : 2 * (k x * g.inner x (Z x) (V.val x)) -
        k x * g.inner x (V.val x) (V.val x) ≤ k x * g.inner x (Z x) (Z x) := by
      have hn := metric_inner_self_nonneg g x (Z x - V.val x)
      simp only [map_sub, sub_apply] at hn
      rw [g.symm x (V.val x) (Z x)] at hn
      have hh := mul_le_mul_of_nonneg_left
        (show 2 * g.inner x (Z x) (V.val x) - g.inner x (V.val x) (V.val x) ≤
          g.inner x (Z x) (Z x) by linarith only [hn]) (hpos x).le
      nlinarith only [hh]
    have hh := integral_mono ((hi.const_mul 2).sub hj) henergy hp
    simp only [Pi.sub_apply] at hh
    rw [integral_sub (hi.const_mul 2) hj, integral_const_mul, ← he, ← hje] at hh
    exact hh
  have hh := hquad (L u)
  have hinv : K (L u) = u := inverse_multiplier g k hpos A B hA hB ha hb u
  rw [hinv] at hh
  have hsym := real_inner_comm (L u) u
  linarith only [hh, hsym]

open private ae_open from RicciFlow.Analysis.Sobolev.NativeSourceOpenExtension in
private lemma original_source_energy (q : SmoothRiemannianMetric I M)
    (k : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < k x)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hU : IsCompact (closure (U : Set M)))
    (Ak Ai : ℝ) (hAk : 0 ≤ Ak) (hAi : 0 ≤ Ai)
    (hak : ∀ x : U, |k (x : M)| ≤ Ak) (hai : ∀ x : U, |(k (x : M))⁻¹| ≤ Ai)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1)
    (b : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
    (hb : b =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)] fun x : U => k (x : M)) :
    let qU := q.restrictOpen U
    let κ : C^∞⟮I, U; ℝ⟯ :=
      ⟨fun x : U => k (x : M), k.contMDiff.comp contMDiff_subtype_val⟩
    let Mult := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
    let R := vectorL2Mul qU (fun x => (κ x)⁻¹)
      (κ.contMDiff.inv₀ (fun x => (hpos x).ne')) Ai hAi hai
    ⟪R (Mult b), Mult b⟫_ℝ ≤
      ∫ x : U, k (x : M) * q.inner x (Z x) (Z x) ∂riemannianVolumeMeasure I U qU := by
  intro qU κ Mult R
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hkU : Integrable (fun x : U => k (x : M)) (riemannianVolumeMeasure I U qU) := by
    have hv : MeasurableEmbedding (Subtype.val : U → M) := U.isOpenEmbedding'.measurableEmbedding
    apply (hv.integrable_map_iff (g := k) (μ := riemannianVolumeMeasure I U qU)).mp
    rw [map_riemannianVolumeMeasure_restrictOpen q U]
    exact (k.contMDiff.continuous.continuousOn.integrableOn_compact hU).mono_set subset_closure
  have hunitU := ae_open q U _ hunit
  have hm : Measurable (fun x : U => k (x : M) * q.inner x (Z x) (Z x)) :=
    (k.contMDiff.continuous.measurable.mul (measurable_test_energy q Z hZ)).comp
      continuous_subtype_val.measurable
  have hiZ : Integrable (fun x : U => k (x : M) * q.inner x (Z x) (Z x))
      (riemannianVolumeMeasure I U qU) := by
    apply hkU.mono' hm.aestronglyMeasurable
    filter_upwards [hunitU] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hpos x).le (metric_inner_self_nonneg q x (Z x)))]
    exact (mul_le_mul_of_nonneg_left hx (hpos x).le).trans_eq (mul_one _)
  apply native_source_energy qU κ (fun x => hpos x) Ak Ai hAk hAi hak hai
    (fun x : U => Z (x : M)) hiZ (Mult b)
  intro V
  obtain ⟨hi, he⟩ :=
    (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose_spec.1.1.1
      b V
  have hh : (fun x : U => b x * qU.inner x (Z (x : M)) (V.val x)) =ᵐ[
      riemannianVolumeMeasure I U qU]
      (fun x : U => κ x * qU.inner x (Z (x : M)) (V.val x)) := by
    filter_upwards [hb] with x hx
    rw [hx]
    rfl
  exact ⟨hi.congr hh, he.trans (integral_congr_ae hh)⟩

set_option maxHeartbeats 1200000 in
-- Retain the actual terminal-test energy in the two-carrier moving identity.
open private proper_slab_evolution from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
open private original_local_weight from
  RicciFlow.Geometry.Flow.RicciFlow.NativeUniformLocalQuotientTime in
open private weighted_nonneg from RicciFlow.Analysis.Sobolev.VectorWeightedEnergyLimit in
/-- Local mass and action retain the actual weighted terminal-test energy. -/
theorem native_local_quotient_source_budget
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (V : TopologicalSpace.Opens M) (hV : IsCompact (closure (V : Set M)))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ (V : Set M))
    (θ : M → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hθnonneg : ∀ x, 0 ≤ θ x) (hθle : ∀ x, θ x ≤ 1)
    (hnear : ∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) :
    nativeLocalQuotientSourceBudgetContract (c := c) S k hT V χ θ hθ := by
  classical
  unfold nativeLocalQuotientSourceBudgetContract
  intro _σV q qV ν pt pr ψ RV
  let FV := Classical.choice (proper_slab_evolution S hS hT hKD V hV)
  have hθV : tsupport θ ⊆ (V : Set M) := by
    intro x hx
    apply hsupp
    apply subset_tsupport χ
    change χ x ≠ 0
    rw [(hnear x hx).self_of_nhds]
    exact one_ne_zero
  have hsub : Icc (c - T) c ×ˢ closure (V : Set M) ⊆ D.regular ×ˢ (univ : Set M) :=
    prod_mono hKD (subset_univ _)
  obtain ⟨A₀, hbnd⟩ := (isCompact_Icc.prod hV).exists_bound_of_continuousOn
    (hk.continuousOn.mono hsub)
  let Aφ := max A₀ 0
  have hAφ : 0 ≤ Aφ := le_max_right _ _
  have haφ : ∀ r ∈ Icc (c - T) c, ∀ x, |θ x * k r x| ≤ Aφ := by
    intro r hr x
    by_cases hx : x ∈ closure (V : Set M)
    · have hkbound : |k r x| ≤ A₀ := hbnd (r, x) ⟨hr, hx⟩
      rw [abs_mul, abs_of_nonneg (hθnonneg x)]
      exact (mul_le_mul_of_nonneg_right (hθle x) (abs_nonneg _)).trans
        ((one_mul _).le.trans (hkbound.trans (le_max_left _ _)))
    · have hz : θ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hxθ => hx (subset_closure (hθV hxθ)))
      rw [hz, zero_mul, abs_zero]
      exact hAφ
  refine ⟨FV, Aφ, hAφ, haφ, ?_⟩
  intro g w hw EnergyForm A hA hs ha U hVU hU _σU qU EU F Z hZ hunit Mult b hb0 Y hY
    value physical mass
  have hweight : ContinuousOn (fun z : ℝ × V => w z.1 z.2)
      (Icc (c - T) c ×ˢ (univ : Set V)) := by
    have hkV : ContinuousOn (fun z : ℝ × V => k z.1 (z.2 : M))
        (Icc (c - T) c ×ˢ (univ : Set V)) :=
      hk.continuousOn.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hKD hp.1, mem_univ _⟩)
    exact (hθ.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.mul hkV
  have hposw : ∀ r ∈ Icc (c - T) c, ∀ x : V, 0 ≤ w r x :=
    fun r hr x => mul_nonneg (hθnonneg x) (hpos r (hKD hr) x).le
  have hlim := vector_weighted_energy_weak_limit qV g FV.metricBound FV.connectionBound
    w hw Aφ hAφ (fun r hr x => haφ r hr x)
    (isSolutionOn_restrictOpen S hS V).smoothMetric hKD hweight hposw
  have hpr : Continuous pr := by
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  have hiY := (hlim pr hpr ν).1 Y
  let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ D.regular := hKD (rev t ht)
  obtain ⟨Al, Bl, hAl, hBl, hsl, hal, hbl, L, hL, _hLu⟩ :=
    original_local_weight q k hk hpos hT hreg V χ hχ hc hsupp
  let Yo := F.vectorH1 (Mult b)
  let E₁ := vectorOpenH1Isometry q U
  obtain ⟨_p, _hm, _hd, _hi, hva, _ht⟩ := F.vectorWeak (Mult b)
  have hforget (a : TensorH1Compl qU 1 0) :
      TensorH1ComplToTensorL2 q 1 0 (E₁ a) = EU (TensorH1ComplToTensorL2 qU 1 0 a) :=
    (exists_unique_native_vector_open_H1_extension q U).choose_spec.1.2
      EU (exists_unique_native_vector_open_extension q U).choose_spec.1.1 |>.1 a
  obtain ⟨Ak, hAk, hak, Ai, Bi, hAi, hBi, hsi, hai, hbi, hact⟩ :=
    native_selected_row_quotient_action S hS k hk hpos hheat hT hKD U hU F
  let gu := fun t => (S.family.metric (c - t)).restrictOpen U
  let hm := fun t ht => F.metricBound (c - t) (rev t ht)
  let hn := fun t ht => F.connectionBound (c - t) (rev t ht)
  let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
    ⟨fun x : U => k (c - t) (x : M), (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
  let inv := fun (t : Icc (0 : ℝ) T) (x : U) => (k (c - t) (x : M))⁻¹
  let R := fun t => vectorL2Mul qU (inv t) (hsi t) Ai hAi (hai t)
  let W := fun t => vectorH1Mul qU (inv t) (hsi t) Ai Bi hAi hBi (hai t) (hbi t)
  let Ft := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv qU (gu t) (hm t t.2) (hn t t.2)
  let Energy := fun r => vectorL2FamilyMass qU gu hm (pt r)
    (R (pt r) (F.vectorL2 (Mult b) (pt r))) (F.vectorL2 (Mult b) (pt r))
  let Diss := fun r =>
    let G := tensorCovGradL2Compl (gu (pt r)) 1 0 (Ft (pt r) (W (pt r) (Yo r)))
    ⟪tensor11L2Mul (gu (pt r)) (κ (pt r)) (κ (pt r)).contMDiff Ak hAk (hak (pt r)) G,
      G⟫_ℝ
  have hact' := hact Z hZ hunit b hb0
  have hDI : Integrable Diss ν := hact'.2.2.2.2.2.2.1
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  have hcreg : c ∈ D.regular := hKD ⟨sub_le_self c hT.le, le_rfl⟩
  have hak₀ : ∀ x : U, |k c (x : M)| ≤ Ak := by
    intro x
    have hh := hak t₀ x
    change |k (c - 0) (x : M)| ≤ Ak at hh
    simpa only [sub_zero] using hh
  have hai₀ : ∀ x : U, |(k c (x : M))⁻¹| ≤ Ai := by
    simpa only [inv, t₀, sub_zero] using hai t₀
  have hinitial : Energy 0 ≤ ∫ x : U, k c (x : M) * q.inner x (Z x) (Z x)
      ∂riemannianVolumeMeasure I U qU := by
    have he0 : Energy 0 = ⟪R t₀ (Mult b), Mult b⟫_ℝ := hact'.2.2.2.1
    rw [he0]
    have hh := original_source_energy q (k c) (hpos c hcreg) U hU
      Ak Ai hAk hAi hak₀ hai₀ Z hZ hunit b hb0
    simpa only [R, inv, t₀, sub_zero, ContMDiffMap.coeFn_mk] using hh
  have hbudget (t : Icc (0 : ℝ) T) :
      Energy t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), Diss r) = Energy 0 :=
    (hact'.2.2.2.2.2.2.2.1 t t.property).2.2.1
  have hdom : ∀ᵐ r ∂ν, EnergyForm (pr r) (Y r) (Y r) ≤ Diss r := by
    filter_upwards [hY, hva] with r hyr hv
    let t := pt r
    have hsp : tsupport (ψ t) ⊆ (V : Set M) := by
      dsimp only [ψ]
      simp only [div_eq_mul_inv]
      exact tsupport_mul_subset_left.trans hsupp
    let loc := (exists_unique_vectorH1_cutoff_localization q V (ψ t) (hsl t)
      Al Bl hAl hBl (hal t) (hbl t) hsp).choose
    have hloc (a : TensorH1Compl q 1 0) : L t a = loc a := by
      apply (vectorOpenH1Isometry q V).injective
      exact (hL.1 t a).trans
        ((exists_unique_vectorH1_cutoff_localization q V (ψ t) (hsl t)
          Al Bl hAl hBl (hal t) (hbl t) hsp).choose_spec.1.1 a).symm
    have hid : Y r = loc (E₁ (Yo r)) := by
      apply vectorH1ToTensorL2_injective qV
      have he := hL.2.1 t (E₁ (Yo r))
      have hv' : TensorH1ComplToTensorL2 qU 1 0 (Yo r) = F.vectorL2 (Mult b) t := hv.symm
      have he' : TensorH1ComplToTensorL2 qV 1 0 (loc (E₁ (Yo r))) =
          RV (vectorL2Mul q (ψ t) (hsl t) Al hAl (hal t) (EU (F.vectorL2 (Mult b) t))) :=
        (congrArg (TensorH1ComplToTensorL2 qV 1 0) (hloc (E₁ (Yo r)))).symm.trans
          (he.trans (congrArg (fun z => RV (vectorL2Mul q (ψ t) (hsl t) Al hAl (hal t) z))
            ((hforget (Yo r)).trans (congrArg EU hv'))))
      have hbnd := vectorL2Mul_bounds_independent q (ψ t) (hs t) A Al hA hAl (ha t) (hal t)
      exact hyr.trans ((congrArg (fun P => RV (P (EU (F.vectorL2 (Mult b) t))))
      hbnd).trans he'.symm)
    have hp := native_sharp_local_quotient_energy q (S.family.metric (c - t))
      (k (c - t)) (hpos _ (hreg t t.2)) V χ hχ hc hsupp
      (fun x => θ x * k (c - t) x) (hθ.mul (k (c - t)).contMDiff)
      Aφ hAφ (haφ (c - t) (rev t t.2))
      (fun x hx => hnear x (tsupport_mul_subset_left hx))
      (fun x => (mul_le_mul_of_nonneg_right (hθle x) (hpos _ (hreg t t.2) x).le).trans_eq
        (one_mul _))
      Al Bl hAl hBl (hal t) (hbl t)
      (FV.metricBound (c - t) (rev t t.2)) (FV.connectionBound (c - t) (rev t t.2))
      U hVU (hm t t.2) (hn t t.2) Ak Ai Bi hAk hAi hBi (hak t) (hai t) (hbi t) (Yo r)
    change EnergyForm (pr r) (loc (E₁ (Yo r))) (loc (E₁ (Yo r))) ≤ Diss r at hp
    exact (congrArg (fun z => EnergyForm (pr r) z z) hid).le.trans hp
  have hnonneg (r : ℝ) : 0 ≤ EnergyForm (pr r) (Y r) (Y r) :=
    weighted_nonneg qV g FV.metricBound FV.connectionBound w hw Aφ hAφ
      (fun r hr x => haφ r hr x) hposw (pr r) (Y r)
  refine ⟨hiY.1, fun t => ?_⟩
  have hmass0 : 0 ≤ mass t :=
    vectorL2Mul_pairing_nonneg (g (c - t)) (w (c - t)) (hw (c - t) (rev t t.property))
      Aφ hAφ (fun x => haφ (c - t) (rev t t.property) x)
      (hposw (c - t) (rev t t.property)) (physical t)
  have hmass : mass t ≤ Energy t := by
    have hp := native_sharp_local_quotient_mass q (S.family.metric (c - t))
      (k (c - t)) (hpos _ (hreg t t.property)) V χ hχ hc hsupp
      (fun x => θ x * k (c - t) x) (hθ.mul (k (c - t)).contMDiff)
      Aφ hAφ (haφ (c - t) (rev t t.property))
      (fun x hx => hnear x (tsupport_mul_subset_left hx))
      (fun x => (mul_le_mul_of_nonneg_right (hθle x)
        (hpos _ (hreg t t.property) x).le).trans_eq (one_mul _))
      A hA (ha t) U hVU (hm t t.property) (hn t t.property)
      (FV.metricBound (c - t) (rev t t.property))
      (FV.connectionBound (c - t) (rev t t.property))
      Ai hAi (hai t) (F.vectorL2 (Mult b) t)
    dsimp only [Energy]
    rw [show pt (t : ℝ) = t from projIcc_of_mem hT.le t.property]
    exact hp
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) T :=
    fun _ hr => ⟨hr.1.le, hr.2.trans t.property.2⟩
  have hμ : volume.restrict (Ioc (0 : ℝ) (t : ℝ)) ≤ ν :=
    Measure.restrict_mono hsub le_rfl
  have hInt : (∫ r in (0 : ℝ)..(t : ℝ), EnergyForm (pr r) (Y r) (Y r)) ≤
      ∫ r in (0 : ℝ)..(t : ℝ), Diss r := by
    rw [intervalIntegral.integral_of_le t.property.1,
      intervalIntegral.integral_of_le t.property.1]
    exact integral_mono_ae (hiY.1.mono_measure hμ) (hDI.mono_measure hμ) (ae_mono hμ hdom)
  refine ⟨hmass0, intervalIntegral.integral_nonneg_of_forall t.property.1 hnonneg, ?_⟩
  calc
    mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), EnergyForm (pr r) (Y r) (Y r)) ≤
        Energy t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), Diss r) :=
      add_le_add hmass (mul_le_mul_of_nonneg_left hInt (by norm_num))
    _ = Energy 0 := hbudget t
    _ ≤ ∫ x : U, k c (x : M) * q.inner x (Z x) (Z x)
        ∂riemannianVolumeMeasure I U qU := hinitial

end DifferentialGeometry.PDE.RicciFlow
end
