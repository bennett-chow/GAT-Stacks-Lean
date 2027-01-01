/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedLocalQuotientEnergy
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactWeightedCutoff
import RicciFlow.Analysis.Sobolev.VectorLocalizedWeightTime

/-! # Uniform fixed-local Bochner H1 quotient bounds -/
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
private lemma integrated_norm_bound {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T : ℝ} (hT : 0 < T)
    (Y : timeL2 X T) (Q a b : ℝ) (hQ : 0 ≤ Q) (hb : 0 ≤ b)
    (D : ℝ → ℝ) (hD : Integrable D (timeMeasure T))
    (hact : (∫ r, D r ∂timeMeasure T) ≤ (1 / 2 : ℝ))
    (hpoint : ∀ᵐ r ∂timeMeasure T, ‖Y r‖ ^ 2 ≤ Q * (a + 2 * b * D r)) :
    ‖Y‖ ^ 2 ≤ Q * (a * T + b) := by
  have hY : Integrable (fun r => ‖Y r‖ ^ 2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Y)).mp (Lp.memLp Y)
  have hr : Integrable (fun r => a + 2 * b * D r) (timeMeasure T) :=
    (integrable_const a).add (hD.const_mul (2 * b))
  have hi := integral_mono_ae hY (hr.const_mul Q) hpoint
  rw [integral_const_mul, integral_add (integrable_const a) (hD.const_mul (2 * b)),
    integral_const, integral_const_mul, timeMeasure_real_univ hT.le, smul_eq_mul] at hi
  calc
    ‖Y‖ ^ 2 = ∫ r, ‖Y r‖ ^ 2 ∂timeMeasure T :=
      DifferentialGeometry.Analysis.Parabolic.TimeSobolev.norm_sq_eq_integral Y
    _ ≤ Q * (T * a + 2 * b * ∫ r, D r ∂timeMeasure T) := hi
    _ ≤ Q * (a * T + b) := by
      apply mul_le_mul_of_nonneg_left _ hQ
      nlinarith [mul_le_mul_of_nonneg_left hact (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hb)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- One fixed-local time H1 bound for all larger proper carriers, actual native
evolution choices and measurable unit terminal tests. -/
def nativeUniformLocalQuotientTimeContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (V : TopologicalSpace.Opens M) (χ : M → ℝ) : Prop :=
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let q := S.family.metric c
  let qV := q.restrictOpen V
  let ν := timeMeasure T
  let pt := projIcc 0 T hT.le
  let ψ := fun (t : Icc (0 : ℝ) T) x => χ x / k (c - t) x
  let RV := (exists_unique_native_vector_open_L2_restriction q V).choose
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ _hB : 0 ≤ B,
    ∃ hs : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (ψ t),
    ∃ ha : ∀ t x, |ψ t x| ≤ A,
    ∃ _hbGrad : ∀ t x, Real.sqrt (q.inner x (gradFun q (ψ t) x) (gradFun q (ψ t) x)) ≤ B,
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧
    ∀ (U : TopologicalSpace.Opens M) (_hVU : V ≤ U)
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
      let Mult := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
      ∀ (b : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
        (_hb : b =ᵐ[riemannianVolumeMeasure I U qU] fun x : U => k c (x : M)),
        let u := Mult b
        ∃! Y : timeL2 (TensorH1Compl qV 1 0) T,
          ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[ν]
            fun r => RV (vectorL2Mul q (ψ (pt r)) (hs (pt r)) A hA (ha (pt r))
              (EU (F.vectorL2 u (pt r))))) ∧ ‖Y‖ ^ 2 ≤ M₀

private lemma original_local_weight
    (q : SmoothRiemannianMetric I M) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (V : TopologicalSpace.Opens M) (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V : Set M)) :
    nativeLocalizedVectorWeightTimeContract q V
      (fun p : ℝ × M => χ p.2 / k (c - p.1) p.2) hT := by
  let J := {t : ℝ | c - t ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  let ψ := fun p : ℝ × M => χ p.2 / k (c - p.1) p.2
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hkJ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => k (c - p.1) p.2) (J ×ˢ (univ : Set M)) :=
    hk.comp hm.contMDiffOn (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ ψ (J ×ˢ (univ : Set M)) :=
    (hχ.comp contMDiff_snd).contMDiffOn.div₀ hkJ
      (fun p hp => (hpos (c - p.1) hp.1 p.2).ne')
  apply exists_native_localized_vector_weight_time q V hJ ψ hψ hc hsupp _ hT hreg
  intro t _ht
  change tsupport (fun x => χ x / k (c - t) x) ⊆ tsupport χ
  simp only [div_eq_mul_inv]
  exact tsupport_mul_subset_left

set_option maxHeartbeats 1200000 in
-- Assembles the same native evolution, two carrier embeddings and weighted time energy.
open private proper_slab_evolution from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
/-- One fixed observation region has a time H1 quotient bound independent of the
larger proper carrier, its native evolution choice and the original unit test. -/
theorem native_uniform_local_quotient_time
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
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1) :
    nativeUniformLocalQuotientTimeContract (c := c) S k hT V χ := by
  unfold nativeUniformLocalQuotientTimeContract
  intro _σV q qV ν pt ψ RV
  let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ D.regular := hKD (rev t ht)
  obtain ⟨A, B, hA, hB, hs, ha, hb, L, hL, _hLu⟩ :=
    original_local_weight q k hk hpos hT hreg V χ hχ hc hsupp
  let FV := Classical.choice (proper_slab_evolution S hS hT hKD V hV)
  let CV := FV.metricConstant
  let KV := FV.connectionConstant
  let Q := Real.sqrt (CV ^ Module.finrank ℝ E) *
    (CV + 2 * (Module.finrank ℝ E : ℝ) * CV ^ 2 * (1 + KV ^ 2))
  have hCV : 0 ≤ CV := zero_le_one.trans FV.metricConstant_ge_one
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨C₀, C₁, hcoeff, _hcut⟩ :=
    exists_native_compact_weighted_cutoff S hS k hk hpos c T hKD χ hχ hc
  let a₀ : ℝ := (C₀ : ℝ) + 2 * (C₁ : ℝ)
  have ha₀ : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  let M₀ := Q * (a₀ * T + (C₀ : ℝ))
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  refine ⟨A, B, hA, hB, hs, ha, hb, M₀, hM₀, ?_⟩
  intro U hVU hU _σU qU EU F Z hZ hunit Mult b hb0 u
  let Y := F.vectorH1 u
  let E₁ := vectorOpenH1Isometry q U
  let Yambient := E₁.toContinuousLinearMap.compLp Y
  obtain ⟨YV, hYV, _hYVu⟩ := hL.2.2.2.2 Yambient
  obtain ⟨_p, _hm, _hd, _hi, hva, _ht⟩ := F.vectorWeak u
  have hforget (a : TensorH1Compl qU 1 0) :
      TensorH1ComplToTensorL2 q 1 0 (E₁ a) = EU (TensorH1ComplToTensorL2 qU 1 0 a) :=
    (exists_unique_native_vector_open_H1_extension q U).choose_spec.1.2
      EU (exists_unique_native_vector_open_extension q U).choose_spec.1.1 |>.1 a
  have hident : (fun r => TensorH1ComplToTensorL2 qV 1 0 (YV r)) =ᵐ[ν]
      fun r => RV (vectorL2Mul q (ψ (pt r)) (hs (pt r)) A hA (ha (pt r))
        (EU (F.vectorL2 u (pt r)))) := by
    filter_upwards [hYV.1, E₁.toContinuousLinearMap.coeFn_compLp Y, hva] with r hr he hv
    have hid : YV r = L (pt r) (E₁ (Y r)) :=
      hr.trans (congrArg (L (pt r)) he)
    exact (congrArg (TensorH1ComplToTensorL2 qV 1 0) hid).trans
      ((hL.2.1 (pt r) (E₁ (Y r))).trans
        (congrArg (fun a => RV (vectorL2Mul q (ψ (pt r)) (hs (pt r)) A hA (ha (pt r)) a))
          ((hforget (Y r)).trans (congrArg EU hv.symm))))
  refine ⟨YV, ⟨hident, ?_⟩, ?_⟩
  · obtain ⟨Ak, hAk, hak, Ai, Bi, hAi, hBi, hsi, hai, hbi, hact⟩ :=
      native_selected_row_quotient_action S hS k hk hpos hheat hT hKD U hU F
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let hm := fun t ht => F.metricBound (c - t) (rev t ht)
    let hn := fun t ht => F.connectionBound (c - t) (rev t ht)
    let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M),
        (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    let inv := fun (t : Icc (0 : ℝ) T) (x : U) => (k (c - t) (x : M))⁻¹
    let R := fun t => vectorL2Mul qU (inv t) (hsi t) Ai hAi (hai t)
    let W := fun t => vectorH1Mul qU (inv t) (hsi t) Ai Bi hAi hBi (hai t) (hbi t)
    let Ft := fun t : Icc (0 : ℝ) T => vectorH1MetricEquiv qU (g t) (hm t t.2) (hn t t.2)
    let Energy := fun r => vectorL2FamilyMass qU g hm (pt r)
      (R (pt r) (F.vectorL2 u (pt r))) (F.vectorL2 u (pt r))
    let Diss := fun r =>
      let G := tensorCovGradL2Compl (g (pt r)) 1 0 (Ft (pt r) (W (pt r) (Y r)))
      ⟪tensor11L2Mul (g (pt r)) (κ (pt r)) (κ (pt r)).contMDiff Ak hAk (hak (pt r)) G,
        G⟫_ℝ
    have hact' := hact Z hZ hunit b hb0
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ Integrable Diss ν ∧ _ ∧
      (Integrable (k c) (riemannianVolumeMeasure I M q) →
        (∫ x, k c x ∂riemannianVolumeMeasure I M q) ≤ 1 →
        ∀ t ∈ Icc (0 : ℝ) T, Energy t ≤ 1 ∧
          (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ)) at hact'
    have hDI := hact'.2.2.2.2.2.2.1
    have hnorm := hact'.2.2.2.2.2.2.2.2 hki hkm
    have hDA : (∫ r, Diss r ∂ν) ≤ (1 / 2 : ℝ) := by
      change (∫ r in Icc (0 : ℝ) T, Diss r) ≤ (1 / 2 : ℝ)
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact (hnorm T ⟨hT.le, le_rfl⟩).2
    apply integrated_norm_bound hT YV Q a₀ (C₀ : ℝ) hQ C₀.coe_nonneg Diss hDI hDA
    filter_upwards [hYV.1, E₁.toContinuousLinearMap.coeFn_compLp Y, hva,
      ae_restrict_mem measurableSet_Icc] with r hr he hv hrt
    let t := pt r
    have hsp : tsupport (ψ t) ⊆ (V : Set M) := by
      dsimp only [ψ]
      simp only [div_eq_mul_inv]
      exact tsupport_mul_subset_left.trans hsupp
    let loc := (exists_unique_vectorH1_cutoff_localization q V (ψ t) (hs t)
      A B hA hB (ha t) (hb t) hsp).choose
    have hloc (a : TensorH1Compl q 1 0) : L t a = loc a := by
      apply (vectorOpenH1Isometry q V).injective
      exact (hL.1 t a).trans
        ((exists_unique_vectorH1_cutoff_localization q V (ψ t) (hs t)
          A B hA hB (ha t) (hb t) hsp).choose_spec.1.1 a).symm
    have hp := native_fixed_local_quotient_energy q (S.family.metric (c - t))
      (k (c - t)) (hpos _ (hreg t t.2)) V χ hχ hc hsupp
      A B hA hB (ha t) (hb t)
      (FV.metricBound (c - t) (rev t t.2)) (FV.connectionBound (c - t) (rev t t.2))
      C₀ C₁ (fun x => (hcoeff (c - t) (rev t t.2) x).1)
      (fun x => (hcoeff (c - t) (rev t t.2) x).2)
      U hVU (hm t t.2) (hn t t.2) Ak Ai Bi hAk hAi hBi (hak t) (hai t) (hbi t) (Y r)
    change ‖loc (E₁ (Y r))‖ ^ 2 ≤ Q * (a₀ *
      vectorL2FamilyMass qU g hm t (R t (TensorH1ComplToTensorL2 qU 1 0 (Y r)))
        (TensorH1ComplToTensorL2 qU 1 0 (Y r)) + 2 * (C₀ : ℝ) * Diss r) at hp
    have hmass : vectorL2FamilyMass qU g hm t
        (R t (TensorH1ComplToTensorL2 qU 1 0 (Y r)))
        (TensorH1ComplToTensorL2 qU 1 0 (Y r)) = Energy r :=
      congrArg (fun a => vectorL2FamilyMass qU g hm t (R t a) a) hv.symm
    have hp' := hp.trans_eq
      (congrArg (fun e => Q * (a₀ * e + 2 * (C₀ : ℝ) * Diss r)) hmass)
    have hid : YV r = loc (E₁ (Y r)) :=
      hr.trans ((congrArg (L t) he).trans (hloc _))
    have heBound : a₀ * Energy r ≤ a₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm r hrt).1 ha₀
    have hsum : a₀ * Energy r + 2 * (C₀ : ℝ) * Diss r ≤
        a₀ + 2 * (C₀ : ℝ) * Diss r := by linarith only [heBound]
    exact (congrArg (fun a => ‖a‖ ^ 2) hid).le.trans
      (hp'.trans (mul_le_mul_of_nonneg_left hsum hQ))
  · intro Y' hY'
    apply Lp.ext
    filter_upwards [hY'.1, hident] with r hr hr'
    exact vectorH1ToTensorL2_injective qV (hr.trans hr'.symm)

end DifferentialGeometry.PDE.RicciFlow
end
