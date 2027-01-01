/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction

/-! # Bounded comparison from the initial continuous trace and the cutoff Laplacian -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- No spatial energy, derivative at the initial clock or uniform initial modulus is needed. -/
def nativeBoundedComparisonContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (s b K B : ℝ) (U : Set ℝ), s < b → s ∈ D.regular → 0 ≤ K →
    IsOpen U → U ⊆ D.regular → Ioc s b ⊆ U →
    slabLogLaplacian S s (b - s) →
    (∀ t ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x) →
    ∀ V : ℝ → C^∞⟮I, M; ℝ⟯,
      ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc s b ×ˢ (univ : Set M)) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => V p.1 p.2) (U ×ˢ (univ : Set M)) →
      (∀ x, V s x ≤ 0) → (∀ t ∈ Ioc s b, ∀ x, V t x ≤ B) →
      (∀ t ∈ Ioc s b, ∀ x, deriv (fun r => V r x) t ≤ ΔG (S.family.metric t) (V t) x) →
      ∀ x, V b x ≤ 0

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open private cutRate heat_slice_dt vanish_limit from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private energy_ftc from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private lap_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
open private rho_bounds from RicciFlow.Analysis.Calculus.ConvexLogCutoff

private lemma cut_transfer (g : SmoothRiemannianMetric I M)
    (v χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ)
    {B : ℝ} (hv : ∀ x, 0 ≤ v x) (hb : ∀ x, v x ≤ B) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, χ x * ΔG g v x ∂μ) ≤ B * ∫ x, |ΔG g χ x| ∂μ := by
  intro μ
  have hg := hasCompactSupport_grad_g g χ hs
  have hi : Integrable (ΔG g χ) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (Δ_g_contMDiff g χ).continuous (hasCompactSupport_divergence_g g hg)
  have hj : Integrable (fun x => v x * ΔG g χ x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (v.contMDiff.continuous.mul (Δ_g_contMDiff g χ).continuous)
      (hasCompactSupport_divergence_g g hg).mul_left
  have h := (compact_scalar_green g (gradG g v) χ hs).2.2
  have k := integral_tangentSectionAction_eq_neg_integral_smul_divergence g v.contMDiff
    (gradG g χ) hg
  have e : (∫ x, χ x * ΔG g v x ∂μ) = ∫ x, v x * ΔG g χ x ∂μ := by
    apply neg_injective
    refine h.symm.trans (Eq.trans ?_ k)
    exact integral_congr_ae (Eventually.of_forall fun x => inner_gradFun g v x (gradFun g χ x))
  rw [e, ← integral_const_mul]
  exact integral_mono hj (hi.abs.const_mul B) fun x =>
    (mul_le_mul_of_nonneg_left (le_abs_self _) (hv x)).trans
      (mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _))

private lemma cut_upper {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hp : ∀ x, 0 ≤ χ x)
    {t K B : ℝ} (ht : t ∈ J) (hk : ∀ x, -K ≤ metricScalarAt (S.family.metric t) x)
    (hv : ∀ x, 0 ≤ V t x) (hb : ∀ x, V t x ≤ B)
    (hd : ∀ x, deriv (fun r => V r x) t ≤ ΔG (S.family.metric t) (V t) x) :
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure I M g
    (∫ x, cutRate g V χ K t x ∂μ) ≤ B * ∫ x, |ΔG g χ x| ∂μ := by
  intro g μ
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => V s p.2) p.1) (J ×ˢ (univ : Set M)) := by
    intro p h
    exact (timeDeriv_smoothAt ((hu p h).contMDiffAt
      ((ho.prod isOpen_univ).mem_nhds h)) (by simp)).contMDiffWithinAt
  have hsc : Continuous (metricScalarAt g) :=
    slice_cont hS.smoothMetric.metricScalar_continuousOn (hj ht)
  have hR : Integrable (cutRate g V χ K t) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (χ.contMDiff.continuous.mul ((slice_cont hθ.continuousOn ht).sub
        ((continuous_const.add hsc).mul (V t).contMDiff.continuous))) hs.mul_right
  refine le_trans ?_ (cut_transfer g (V t) χ hs hv hb)
  exact integral_mono hR (compact_scalar_green g (gradG g (V t)) χ hs).2.1 fun x =>
    mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg (neg_le_iff_add_nonneg'.mp (hk x)) (hv x))).trans (hd x))
      (hp x)

omit [I.Boundaryless] in
private lemma cut_trace {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s b K C : ℝ} (hsb : s < b) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hreg : Icc s b ⊆ D.regular) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (hm : Ioc s b ⊆ J) (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (hcont : ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc s b ×ˢ (univ : Set M)))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    (hz : ∀ x, V s x = 0) (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
    (∀ t ∈ Ioc s b, (∫ x, cutRate (S.family.metric t) V χ K t x ∂μ t) ≤ C) →
    Real.exp (-K * (b - s)) * (∫ x, χ x * V b x ∂μ b) ≤ (b - s) * C := by
  intro μ h
  let F := fun t => ∫ x, χ x * V t x ∂μ t
  have he : ContinuousOn F (Icc s b) :=
    continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
      (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) hreg α i j).continuousOn) (fun t x => χ x * V t x)
      ((χ.contMDiff.continuous.comp continuous_snd).continuousOn.mul hcont)
      (K := tsupport χ) hs (fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have hf : Tendsto F (𝓝[>] s) (𝓝 (F s)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hsb]
    exact (he s (left_mem_Icc.mpr hsb.le)).mono Ioo_subset_Icc_self
  have ht : Tendsto (fun a => b - a) (𝓝[>] s) (𝓝 (b - s)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hl := ((ht.const_mul (-K)).rexp.mul_const (F b)).sub hf
  have hf₀ : F s = 0 := by simp [F, hz]
  rw [hf₀, sub_zero] at hl
  apply le_of_tendsto_of_tendsto hl (ht.mul_const C)
  filter_upwards [Ioo_mem_nhdsGT hsb] with a ha
  have hr (r : ℝ) (h' : r ∈ Icc 0 (b - a)) : a + r ∈ Ioc s b :=
    ⟨ha.1.trans_le (le_add_of_nonneg_right h'.1), by linarith [h'.2]⟩
  obtain ⟨hi, heq⟩ := energy_ftc S hS ho hj V hu K (a := a) (sub_pos.mpr ha.2)
    (fun r h' => hm (hr r h')) χ hs
  have hh := integral_mono_ae hi (integrable_const C) (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := b - a))]
      with r h'
    refine le_trans (mul_le_mul_of_nonneg_left (h _ (hr r h')) (Real.exp_pos _).le) ?_
    exact mul_le_of_le_one_left hc (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) h'.1)))
  rw [heq, integral_const, timeMeasure_real_univ (sub_pos.mpr ha.2).le, smul_eq_mul] at hh
  simpa only [add_sub_cancel, add_zero] using hh

private lemma profile_le (x : ℝ) : rho x ∈ Icc 0 (max 0 x) := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]
    exact rho_bounds h
  rw [rho_spec.2.2.1 _ h, max_eq_left h]
  exact ⟨le_rfl, le_rfl⟩

private lemma profile_nonpos {x : ℝ} (h : rho x = 0) : x ≤ 0 := by
  have hm : IsLocalMin rho x := Eventually.of_forall fun y => h.le.trans (profile_le y).1
  exact Real.smoothTransition.zero_iff_nonpos.mp
    ((rho_spec.2.2.2.1 x).symm.trans hm.deriv_eq_zero)

/-- Transfer to the cutoff twice, then take the source limit before exhausting the carrier. -/
theorem native_bounded_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeBoundedComparisonContract S := by
  intro hS s b K B J hsb hs hk ho hj hm hl hr V hcont hu hz hb hd
  obtain ⟨hc, _, h₀, _, hp, hpp, _⟩ := rho_spec
  let W : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
    ⟨fun x => rho (V t x), hc.contMDiff.comp (V t).contMDiff⟩
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => W p.1 p.2) (J ×ˢ (univ : Set M)) :=
    hc.contMDiff.comp_contMDiffOn hu
  have hw (t : ℝ) (ht : t ∈ Ioc s b) (x : M) :
      deriv (fun r => W r x) t ≤ ΔG (S.family.metric t) (W t) x := by
    have hh := ((hc.differentiable (by simp) (V t x)).hasDerivAt.comp t
      (heat_slice_dt ho hu (hm ht) x)).deriv
    refine le_trans (le_of_eq hh) ?_
    refine le_trans ?_ (Δ_g_comp_smooth (S.family.metric t) (V t) rho hc x).symm.le
    exact (mul_le_mul_of_nonneg_left (hd t ht x) (hp _).1).trans
      (le_add_of_nonneg_right (mul_nonneg (hpp _) (metric_inner_self_nonneg _ x _)))
  have hreg : Icc s b ⊆ D.regular := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · exact e ▸ hs
    exact hj (hm ⟨e, ht.2⟩)
  obtain ⟨L, C, hL, hpr, hf⟩ := hl
  let χ := logCut L
  have hχ := logCut_support L hpr
  have hpos (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  let cost := fun j : ℕ => 2 * C / ((j : ℝ) + 1)
  have hlim : Tendsto cost atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  let A := max 0 B
  have ha : 0 ≤ A := le_max_left _ _
  have hl' := ((hlim.const_mul A).const_mul (b - s)).pow 2
  rw [mul_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hl'
  suffices ∀ x, W b x = 0 from fun x => profile_nonpos (this x)
  refine vanish_limit (S.family.metric b) (W b) (fun x => (profile_le (V b x)).1) χ hχ
    hpos (fun x => tendsto_cutoff (-L x)) (Real.exp_pos (-K * (b - s))) hl' ?_
  intro j
  have hlap (t : ℝ) (ht : t ∈ Ioc s b) :
      (∫ x, |ΔG (S.family.metric t) (χ j) x|
        ∂riemannianVolumeMeasure I M (S.family.metric t)) ≤ cost j := by
    have h := (lap_cost _ L j (hχ j) C
      (hf (t - s) ⟨sub_nonneg.mpr ht.1.le, sub_le_sub_right ht.2 s⟩)).2
    rwa [add_sub_cancel] at h
  have hcost : 0 ≤ cost j :=
    (integral_nonneg fun _ => abs_nonneg _).trans (hlap b ⟨hsb, le_rfl⟩)
  refine pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x =>
    mul_nonneg (hpos j x).1 (profile_le (V b x)).1)) ?_ _
  refine cut_trace S hS hsb hk (mul_nonneg ha hcost) hreg ho hj hm W
    (hc.continuous.comp_continuousOn hcont) hu' (fun x => h₀ _ (hz x)) _ (hχ j) ?_
  intro t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlap t ht) ha)
  exact cut_upper S hS ho hj W hu' _ (hχ j) (fun x => (hpos j x).1) (hm ht) (hr t ht)
    (fun x => (profile_le (V t x)).1)
    (fun x => (profile_le (V t x)).2.trans (max_le_max le_rfl (hb t ht x))) (hw t ht)

end DifferentialGeometry.PDE.RicciFlow
end
