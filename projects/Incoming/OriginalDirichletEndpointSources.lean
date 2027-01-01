/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEndpoint
import OriginalConjugatePrefixSources

/-! # Uniform terminal approximation on all large open sets -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- One compact threshold precedes the test, the open domain and the starting time.
The approximation norm uses the physical final measure on the whole manifold. -/
def nativeDirichletEndpointContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a c b K B : ℝ, a < c → c < b → Ico a b ⊆ D.regular →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    0 ≤ K → 0 ≤ B → (∀ t ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (g t) x) →
    slabLogLaplacian S a (c - a) → IsFiniteMeasure (μ a) →
    ∀ ε : ℝ, 0 < ε → ∃ C : Set M, IsCompact C ∧
      ∀ W : TopologicalSpace.Opens M, C ⊆ (W : Set M) →
        let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
        let SW := solutionOnRestrictOpen S W
        let ν := riemannianVolumeMeasure II W (SW.family.metric c)
        ∀ (s : ℝ) (_ : s ∈ Ico a c) (U : ℝ → W → ℝ) (V : ℝ → M → ℝ) (z : Lp ℝ 2 ν),
          nativeContinuousHeat SW s c U → nativeContinuousHeat S s b V →
          (∀ x : W, U s x = V s x) → (∀ t ∈ Ico s c, ∀ x, |U t x| ≤ B) →
          (∀ t ∈ Icc s c, ∀ x, |V t x| ≤ B) →
          Tendsto (fun t => ∫ x, (U t x - z x) ^ 2 ∂ν) (𝓝[<] c) (𝓝 0) →
          (∫ x, (scalarOpenL2Isometry (g c) W z x - V c x) ^ 2 ∂μ c) < ε


open DifferentialGeometry.Integral.DivergenceTheorem
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
open private zero_extension_measurable from OriginalHeatUniformCauchySources
open private local_cost from OriginalKilledCutCostSources
open private rawExtension_not_mem from RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private lemma inner_heat (S : SolutionOn (I := II) (M := M) D)
    (W : TopologicalSpace.Opens M) [SigmaCompactSpace W]
    {s c b : ℝ} (hc : c < b) {V : ℝ → M → ℝ} (hV : nativeContinuousHeat S s b V) :
    nativeContinuousHeat (solutionOnRestrictOpen S W) s c (fun r x => V r x) := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, ℝ).prod II) ∞
      (fun p : ℝ × W => (p.1, (p.2 : M))) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  obtain ⟨u, hu, hue⟩ := hV.2.1
  let v (r : ℝ) : C^∞⟮II, W; ℝ⟯ := ⟨fun x => u r x, (u r).contMDiff.comp contMDiff_subtype_val⟩
  have hi : Ioo s c ⊆ Ioo s b := Ioo_subset_Ioo le_rfl hc.le
  refine ⟨hV.1.comp hm.continuous.continuousOn
      (fun _ h => ⟨⟨h.1.1, h.1.2.trans hc⟩, mem_univ _⟩),
    ⟨v, ⟨hu.1.comp hm.contMDiffOn (fun _ h => ⟨hi h.1, mem_univ _⟩), ?_⟩,
      fun r hr x => hue r (hi hr) x⟩, ?_⟩
  · intro r hr x
    let g := S.family.metric r
    have he : ΔG (g.restrictOpen W) (v r) x = ΔG g (u r) x := by
      have h₁ : laplacian (LeviCivita (g.restrictOpen W)) (g.restrictOpen W) (v r) x =
          ΔG (g.restrictOpen W) (v r) x := laplacian_levi_eq _ (v r).contMDiff x
      have h₂ : laplacian (LeviCivita g) g (u r) x = ΔG g (u r) x :=
        laplacian_levi_eq g (u r).contMDiff x
      rw [← h₁, ← h₂]
      exact laplacian_restrictOpen_of_contMDiffAt g W (((u r).contMDiff x).of_le (by simp))
    change HasDerivAt (fun t => u t x) (ΔG (g.restrictOpen W) (v r) x) r
    rw [he]
    exact hu.2 r (hi hr) x
  intro t ht
  obtain ⟨C, hC⟩ := hV.2.2 t (hi ht)
  exact ⟨C, fun r hr x => hC r hr x⟩

private lemma extend_square (g : SmoothRiemannianMetric II M)
    (W : TopologicalSpace.Opens M) [SigmaCompactSpace W] (w : W → ℝ)
    (z : Lp ℝ 2 (riemannianVolumeMeasure II W (g.restrictOpen W))) :
    (∫ x, (nativeSublevelLift W w x - scalarOpenL2Isometry g W z x) ^ 2
      ∂riemannianVolumeMeasure II M g) =
      ∫ x, (w x - z x) ^ 2 ∂riemannianVolumeMeasure II W (g.restrictOpen W) := by
  let f := (Subtype.val : W → M).extend (z : W → ℝ) 0
  have h0 (x : M) (hx : x ∉ (W : Set M)) : (nativeSublevelLift W w x - f x) ^ 2 = 0 := by
    have he : f x = 0 := rawExtension_not_mem W z hx
    change x ∉ W at hx
    simp only [nativeSublevelLift, dite_eq_right hx, he, sub_self, zero_pow (by decide : 2 ≠ 0)]
  trans ∫ x, (nativeSublevelLift W w x - f x) ^ 2 ∂riemannianVolumeMeasure II M g
  · apply integral_congr_ae
    filter_upwards [scalarOpenL2Isometry_coe g W z] with x hx
    rw [hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← map_riemannianVolumeMeasure_restrictOpen g W,
    W.isOpenEmbedding'.measurableEmbedding.integral_map]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have he : f x = z x := Subtype.val_injective.extend_apply _ _ x
  simp only [nativeSublevelLift, dite_eq_left x.property, he]

private lemma earlier_estimate {a s t K H y : ℝ} (ha : a ≤ s) (ht : s < t) (hk : 0 ≤ K)
    (hh : 0 ≤ H) (h : Real.exp (-K * (t - s)) * y ≤ (t - s) * H) :
    Real.exp (-K * (t - a)) * y ≤ (t - a) * H := by
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h ⊢
  have he := sub_le_sub_left ha t
  exact h.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hk))
    (mul_le_mul_of_nonneg_right he hh) (mul_nonneg (sub_nonneg.mpr ht.le) hh)
    (Real.exp_pos _).le)

private lemma window_comparison (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {a c b K B : ℝ} (hac : a < c) (hc : c < b)
    (hr : Ico a b ⊆ D.regular) (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hK : ∀ t ∈ Ioo a b, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x)
    (hl : slabLogLaplacian S a (c - a))
    (hμ : IsFiniteMeasure (riemannianVolumeMeasure II M (S.family.metric a)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : Set M, IsCompact C ∧ ∀ W : TopologicalSpace.Opens M, C ⊆ (W : Set M) →
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
      ∀ (s : ℝ) (_ : s ∈ Ico a c) (U : ℝ → W → ℝ) (V : ℝ → M → ℝ),
        nativeContinuousHeat (solutionOnRestrictOpen S W) s c U →
        nativeContinuousHeat S s b V → (∀ x : W, U s x = V s x) →
        (∀ t ∈ Ico s c, ∀ x, |U t x| ≤ B) → (∀ t ∈ Icc s c, ∀ x, |V t x| ≤ B) →
        ∀ t ∈ Ioo s c, (∫ x, (nativeSublevelLift W (U t) x - V t x) ^ 2
          ∂riemannianVolumeMeasure II M (S.family.metric t)) < δ := by
  have hreg := (Ico_subset_Ico le_rfl hc.le).trans hr
  obtain ⟨χ, A, ha, hs, hp, hA, he⟩ := native_uniform_heat_test S hS a c K B hac
    hreg hk (fun r h => hK r ⟨h.1, h.2.trans hc⟩) hl hμ δ hδ
  refine ⟨_, hs, ?_⟩
  intro W hW _σ s hsc U V hu hv h0 huB hvB t ht
  let g := S.family.metric
  let SW := solutionOnRestrictOpen S W
  let η : C^∞⟮II, W; ℝ⟯ := ⟨fun x => χ x, χ.contMDiff.comp contMDiff_subtype_val⟩
  have hη : HasCompactSupport η := by
    have hcompact := Topology.IsInducing.subtypeVal.isCompact_preimage' hs
      (show tsupport (χ : M → ℝ) ⊆ range (Subtype.val : W → M) by
        rw [Subtype.range_coe]; exact hW)
    apply hcompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ ((isClosed_tsupport χ).preimage continuous_subtype_val)
    exact fun x hx => subset_tsupport χ hx
  have hi := Ioo_subset_Ioo hsc.1 (le_refl c)
  have hpair := native_continuous_heat_pair SW (isSolutionOn_restrictOpen S hS W)
    s c B K A U (fun r x => V r x) η ((Ico_subset_Ico hsc.1 le_rfl).trans hreg)
    hk ha hu (inner_heat S W hc hv) (funext h0) hη (fun x => hp x)
    (fun r h x => ⟨huB r (Ioo_subset_Ico_self h) x, hvB r (Ioo_subset_Icc_self h) x,
      (hK r ⟨(hi h).1, h.2.trans hc⟩ x).trans_eq (metricScalarAt_restrictOpen (g r) W x).symm⟩)
    (fun r h => (local_cost (g r) W χ hs).trans (hA r (hi h))) t ht
  let w := nativeSublevelLift W (U t)
  have hw (x : W) : w x = U t x := dite_eq_left x.property
  have ho (x : M) (hx : x ∉ (W : Set M)) : w x = 0 := dite_eq_right hx
  have hm : Measurable w := zero_extension_measurable W w
    (by rw [show (W : Set M).domRestrict w = U t from funext hw]
        exact slice_cont hu.1 (Ioo_subset_Ico_self ht)) ho
  have hv' : Continuous (V t) := slice_cont hv.1 ⟨ht.1.le, ht.2.trans hc⟩
  refine he t (Ioo_subset_Ico_self (hi ht)) (fun x => w x - V t x) (hm.sub hv'.measurable) ?_
    (earlier_estimate hsc.1 ht.1 hk (mul_nonneg (sq_nonneg _) ha) ?_)
  · intro x
    have hb : |w x| ≤ B := by
      by_cases hx : x ∈ (W : Set M)
      · exact (congrArg abs (hw ⟨x, hx⟩)).le.trans (huB t (Ioo_subset_Ico_self ht) _)
      rw [ho x hx, abs_zero]
      exact hB
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hb (hvB t (Ioo_subset_Icc_self ht) x))
  refine le_trans (le_of_eq (congrArg (Real.exp (-K * (t - s)) * ·) ?_)) hpair
  have hzero (x : M) (hx : x ∉ (W : Set M)) : χ x * (w x - V t x) ^ 2 = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hW x) hx), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← map_riemannianVolumeMeasure_restrictOpen (g t) W,
    W.isOpenEmbedding'.measurableEmbedding.integral_map]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change χ x * (w x - V t x) ^ 2 = χ x * (U t x - V t x) ^ 2
  rw [hw]

/-- Control both the omitted part of the manifold and the interior change
without any endpoint regularity at the lateral boundary. -/
theorem native_dirichlet_endpoint (S : SolutionOn (I := II) (M := M) D) :
    nativeDirichletEndpointContract S := by
  intro hS a c b K B hac hc hr g μ hk hB hK hl hμ ε hε
  let R := Real.exp (K * (b - a))
  have hR : 0 < R := Real.exp_pos _
  let δ := ε / 2 / R
  have hδ : 0 < δ := div_pos (half_pos hε) hR
  obtain ⟨C, hC, hw⟩ := window_comparison S hS hac hc hr hk hB hK hl hμ δ hδ
  refine ⟨C, hC, ?_⟩
  intro W hW _σ SW ν s hs U V z hu hv h0 huB hvB hz
  let Ω := ENNReal.ofReal R • μ a
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hf (t : ℝ) (ht : t ∈ Ioo a b) : IsFiniteMeasure (μ t) :=
    isFiniteMeasure_of_le Ω (regular_volume_bound S hS hk hr hK ht)
  let w := fun t => nativeSublevelLift W (U t)
  have hu' (t : ℝ) (ht : t ∈ Ioo s c) : Measurable (w t) ∧ ∀ x, |w t x| ≤ B := by
    have hw' (x : W) : w t x = U t x := dite_eq_left x.property
    have ho (x : M) (hx : x ∉ (W : Set M)) : w t x = 0 := dite_eq_right hx
    refine ⟨zero_extension_measurable W (w t) ?_ ho, ?_⟩
    · rw [show (W : Set M).domRestrict (w t) = U t from funext hw']
      exact slice_cont hu.1 (Ioo_subset_Ico_self ht)
    intro x
    by_cases hx : x ∈ (W : Set M)
    · exact (congrArg abs (hw' ⟨x, hx⟩)).le.trans (huB t (Ioo_subset_Ico_self ht) _)
    rw [ho x hx, abs_zero]
    exact hB
  have hi : Icc s c ⊆ Ico s b := fun _ h => ⟨h.1, h.2.trans_lt hc⟩
  have hv' (t : ℝ) (ht : t ∈ Icc s c) : Measurable (V t) ∧ ∀ x, |V t x| ≤ B :=
    ⟨(slice_cont hv.1 (hi ht)).measurable, hvB t ht⟩
  refine lt_of_le_of_lt (native_square_endpoint (μ c) (hf c ⟨hac, hc⟩) s c B (ε / 2) w V
    (scalarOpenL2Isometry (g c) W z) hs.2 hu' hv' ?_ ?_ ?_) (half_lt_self hε)
  · intro x
    exact hv.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨hi h, mem_univ _⟩)
  · exact hz.congr' (Eventually.of_forall fun t => (extend_square (g c) W (U t) z).symm)
  intro t ht
  have hat := hs.1.trans_lt ht.1
  have htb := ht.2.trans hc
  have : IsFiniteMeasure (μ t) := hf t ⟨hat, htb⟩
  have hd : μ c ≤ ENNReal.ofReal (Real.exp (K * (b - t))) • μ t :=
    regular_volume_bound S hS hk ((Ico_subset_Ico hat.le le_rfl).trans hr)
      (fun r h => hK r ⟨hat.trans h.1, h.2⟩) ⟨ht.2, hc⟩
  have hint : Integrable (fun x => (w t x - V t x) ^ 2) (μ t) := by
    have ht' := Ioo_subset_Icc_self ht
    refine (integrable_const ((B + B) ^ 2)).mono'
      (((hu' t ht).1.sub (hv' t ht').1).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (((abs_sub _ _).trans (add_le_add ((hu' t ht).2 x)
      (hvB t ht' x))).trans (le_abs_self _))
  have h := integral_mono_measure hd (ae_of_all _ fun x => sq_nonneg (w t x - V t x))
    (hint.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at h
  have he : Real.exp (K * (b - t)) ≤ R :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hat.le b) hk)
  exact h.trans ((mul_le_mul_of_nonneg_left (hw W hW s hs U V hu hv h0 huB hvB t ht).le
    (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right he hδ.le).trans_eq (mul_div_cancel₀ _ hR.ne')))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_dirichlet_endpoint))

end DifferentialGeometry.PDE.RicciFlow
end
