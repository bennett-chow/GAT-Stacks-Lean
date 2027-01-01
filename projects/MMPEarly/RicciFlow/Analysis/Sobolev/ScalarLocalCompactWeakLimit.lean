/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarLocalSpaceTimeCompactness
import RicciFlow.Analysis.Sobolev.ScalarMetricCompactTest
import RicciFlow.Analysis.Sobolev.ScalarGalerkinWeakCompactness
import RicciFlow.Analysis.Sobolev.ScalarH1CompactCutoff
import DifferentialGeometry.Analysis.Integration.Lp.Steklov

/-!
# Identifying local strong limits of scalar weak evolutions

One refined subsequence carries the original local strong limit, a weak source,
and a native H¹ weak limit. The physical compact-test equation passes along it.
-/

noncomputable section
open Filter Set MeasureTheory Function
open scoped Topology NNReal ENNReal InnerProductSpace RealInnerProductSpace

private theorem hilbert_weak_subsequence
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (s : ℕ → V) (R : ℝ≥0) (hs : ∀ n, ‖s n‖ ≤ (R : ℝ)) :
    ∃ (a : V) (φ : ℕ → ℕ), StrictMono φ ∧ ‖a‖ ≤ (R : ℝ) ∧
      ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (s (φ n))) atTop (𝓝 (l a)) := by
  let K := (Submodule.span ℝ (Set.range s)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (K : Set V) := by
    simpa only [K, Submodule.topologicalClosure_coe] using
      (Set.countable_range s).isSeparable.span (R := ℝ) |>.closure
  let : TopologicalSpace.SeparableSpace K := hsep.separableSpace
  let t : ℕ → K := fun n => ⟨s n,
    (Submodule.span ℝ (Set.range s)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self n))⟩
  let z : ℕ → WeakDual ℝ K := fun n =>
    (InnerProductSpace.toDual ℝ K (t n)).toWeakDual
  have hz : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ K) (R : ℝ) := by
    intro n
    rw [Set.mem_preimage, mem_closedBall_zero_iff]
    change ‖InnerProductSpace.toDual ℝ K (t n)‖ ≤ (R : ℝ)
    rw [(InnerProductSpace.toDual ℝ K).norm_map]
    exact hs n
  obtain ⟨w, hw, φ, hφ, hwlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ K (0 : StrongDual ℝ K) (R : ℝ)) hz
  let b : K := (InnerProductSpace.toDual ℝ K).symm w.toStrongDual
  let a : V := b
  refine ⟨a, φ, hφ, ?_, ?_⟩
  · have hw' : ‖w.toStrongDual‖ ≤ (R : ℝ) := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hw
    simpa only [a, b, Submodule.norm_coe, (InnerProductSpace.toDual ℝ K).symm.norm_map]
      using hw'
  · intro l
    let q : StrongDual ℝ K := l.comp K.subtypeL
    let v : K := (InnerProductSpace.toDual ℝ K).symm q
    have heq (n : ℕ) : z n v = l (s n) := by
      calc
        z n v = ⟪t n, v⟫_ℝ := rfl
        _ = ⟪v, t n⟫_ℝ := real_inner_comm _ _
        _ = q (t n) := InnerProductSpace.toDual_symm_apply
        _ = l (s n) := rfl
    have hval : w v = l a := by
      calc
        w v = ⟪b, v⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪v, b⟫_ℝ := real_inner_comm _ _
        _ = q b := InnerProductSpace.toDual_symm_apply
        _ = l a := rfl
    simpa only [Function.comp_def, heq, hval] using
      ((WeakDual.eval_continuous v).tendsto w).comp hwlim

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma holder_mixed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure ℝ} (η : Lp ℝ 2 μ) (f : Lp V 2 μ) :
    (∫ x, ‖η x‖ * ‖f x‖ ∂μ) ≤ ‖η‖ * ‖f‖ := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖η x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp η).norm)
    (show MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp f).norm)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ ((2 : ℝ)⁻¹) = r := by
    rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa only [norm_norm, Real.rpow_two, one_div, lp_square,
    hroot _ (norm_nonneg _)] using hh

private lemma exists_weighted_load {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : ℝ → V →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × V => R p.1 p.2)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r a, |R r a| ≤ B * ‖a‖) (μ : Measure ℝ) (η : Lp ℝ 2 μ) :
    ∃ ℓ : Lp V 2 μ →L[ℝ] ℝ, ∀ f : Lp V 2 μ,
      Integrable (fun r => η r * R r (f r)) μ ∧
      ℓ f = ∫ r, η r * R r (f r) ∂μ ∧ |ℓ f| ≤ B * ‖η‖ * ‖f‖ := by
  have hmeas (f : Lp V 2 μ) : AEStronglyMeasurable (fun r => η r * R r (f r)) μ :=
    (Lp.memLp η).aestronglyMeasurable.mul (hc.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp f).aestronglyMeasurable))
  have hpoint (f : Lp V 2 μ) (r : ℝ) : ‖η r * R r (f r)‖ ≤ B * (‖η r‖ * ‖f r‖) := by
    rw [norm_mul, Real.norm_eq_abs (R r (f r))]
    calc
      _ ≤ ‖η r‖ * (B * ‖f r‖) := mul_le_mul_of_nonneg_left (hb r (f r)) (norm_nonneg _)
      _ = _ := by ring
  have hi (f : Lp V 2 μ) : Integrable (fun r => η r * R r (f r)) μ := by
    apply (((Lp.memLp η).norm.integrable_mul (Lp.memLp f).norm).const_mul B).mono' (hmeas f)
    exact ae_of_all _ (hpoint f)
  have hbound (f : Lp V 2 μ) : |∫ r, η r * R r (f r) ∂μ| ≤ B * ‖η‖ * ‖f‖ := by
    calc
      _ ≤ ∫ r, ‖η r * R r (f r)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ r, B * (‖η r‖ * ‖f r‖) ∂μ := integral_mono (hi f).norm
        (((Lp.memLp η).norm.integrable_mul (Lp.memLp f).norm).const_mul B) (hpoint f)
      _ = B * (∫ r, ‖η r‖ * ‖f r‖ ∂μ) := integral_const_mul _ _
      _ ≤ B * (‖η‖ * ‖f‖) := mul_le_mul_of_nonneg_left (holder_mixed η f) hB
      _ = _ := by ring
  let L : Lp V 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ r, η r * R r (f r) ∂μ
      map_add' := by
        intro f k
        rw [← integral_add (hi f) (hi k)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f k] with r hr
        simp only [hr, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with r hr
        simp only [hr, Pi.smul_apply, map_smul, smul_eq_mul]
        ring }
  let ℓ := L.mkContinuous (B * ‖η‖) (fun f => hbound f)
  exact ⟨ℓ, fun f => ⟨hi f, rfl, hbound f⟩⟩

private lemma weak_refinement
    {X Y L : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (K : X →L[ℝ] L) (v : ℕ → X) (f : ℕ → Y) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ n, ‖v n‖ ≤ R) (hf : ∀ n, ‖f n‖ ≤ R)
    (σ₀ : ℕ → ℕ) (b : L)
    (hb : Tendsto (fun n => K (v (σ₀ n))) atTop (𝓝 b)) :
    ∃ (τ : ℕ → ℕ) (a : X) (q : Y), StrictMono τ ∧ ‖a‖ ≤ R ∧ ‖q‖ ≤ R ∧
      (∀ ℓ : X →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (v (σ₀ (τ n)))) atTop (𝓝 (ℓ a))) ∧
      (∀ ℓ : Y →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (f (σ₀ (τ n)))) atTop (𝓝 (ℓ q))) ∧ b = K a := by
  obtain ⟨a,τ,hτ,ha,hva⟩ := hilbert_weak_subsequence (fun n => v (σ₀ n)) ⟨R,hR⟩
    (fun n => hv (σ₀ n))
  obtain ⟨q,θ,hθ,hq,hfq⟩ := hilbert_weak_subsequence (fun n => f (σ₀ (τ n))) ⟨R,hR⟩
    (fun n => hf (σ₀ (τ n)))
  refine ⟨τ ∘ θ,a,q,hτ.comp hθ,ha,hq,fun ℓ => (hva ℓ).comp hθ.tendsto_atTop,hfq,?_⟩
  apply ext_inner_left ℝ
  intro w
  have hs := ((innerSL ℝ w).continuous.tendsto b).comp (hb.comp hτ.tendsto_atTop)
  have hw := hva ((innerSL ℝ w).comp K)
  exact tendsto_nhds_unique hs hw

private lemma weighted_limit {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {lo hi : ℝ} (R : ℝ → Y →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × Y => R p.1 p.2)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r a, |R r a| ≤ B * ‖a‖)
    (z : ℕ → Lp Y 2 (volume.restrict (Icc lo hi)))
    (a : Lp Y 2 (volume.restrict (Icc lo hi)))
    (hw : ∀ ℓ : Lp Y 2 (volume.restrict (Icc lo hi)) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (z n)) atTop (𝓝 (ℓ a)))
    (η : ℝ → ℝ) (hη : ContinuousOn η (Icc lo hi)) :
    Integrable (fun r => η r * R r (a r)) (volume.restrict (Icc lo hi)) ∧
    (∀ n, Integrable (fun r => η r * R r (z n r)) (volume.restrict (Icc lo hi))) ∧
    Tendsto (fun n => ∫ r, η r * R r (z n r) ∂volume.restrict (Icc lo hi)) atTop
      (𝓝 (∫ r, η r * R r (a r) ∂volume.restrict (Icc lo hi))) := by
  have hηp : MemLp η 2 (volume.restrict (Icc lo hi)) :=
by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
    apply MemLp.of_bound (hη.aestronglyMeasurable measurableSet_Icc) C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hC r hr
  let h := hηp.toLp η
  obtain ⟨ℓ,hℓ⟩ := exists_weighted_load R hc hB hb (volume.restrict (Icc lo hi)) h
  have he (v : Lp Y 2 (volume.restrict (Icc lo hi))) :
      (fun r => h r * R r (v r)) =ᵐ[volume.restrict (Icc lo hi)]
        (fun r => η r * R r (v r)) := by
    filter_upwards [hηp.coeFn_toLp] with r hr
    rw [hr]
  have hh (v : Lp Y 2 (volume.restrict (Icc lo hi))) :=
    (hℓ v).2.1.trans (integral_congr_ae (he v))
  refine ⟨(hℓ a).1.congr (he a),fun n => (hℓ (z n)).1.congr (he (z n)),?_⟩
  simpa only [hh] using hw ℓ


private lemma weighted_limit_ae {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {lo hi : ℝ} (R : ℝ → Y →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × Y => R p.1 p.2)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r a, |R r a| ≤ B * ‖a‖)
    (z : ℕ → Lp Y 2 (volume.restrict (Icc lo hi)))
    (a : Lp Y 2 (volume.restrict (Icc lo hi)))
    (hw : ∀ ℓ : Lp Y 2 (volume.restrict (Icc lo hi)) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (z n)) atTop (𝓝 (ℓ a)))
    (zn : ℕ → ℝ → ℝ) (v : ℝ → ℝ)
    (hz : ∀ n, zn n =ᵐ[volume.restrict (Icc lo hi)] (fun r => R r (z n r)))
    (hv : v =ᵐ[volume.restrict (Icc lo hi)] (fun r => R r (a r)))
    (η : ℝ → ℝ) (hη : ContinuousOn η (Icc lo hi)) :
    Integrable (fun r => η r * v r) (volume.restrict (Icc lo hi)) ∧
    (∀ n, Integrable (fun r => η r * zn n r) (volume.restrict (Icc lo hi))) ∧
    Tendsto (fun n => ∫ r, η r * zn n r ∂volume.restrict (Icc lo hi)) atTop
      (𝓝 (∫ r, η r * v r ∂volume.restrict (Icc lo hi))) := by
  have he : (fun r => η r * v r) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => η r * R r (a r)) := by
    filter_upwards [hv] with r hr
    rw [hr]
  have hen (n : ℕ) : (fun r => η r * zn n r) =ᵐ[volume.restrict (Icc lo hi)]
      (fun r => η r * R r (z n r)) := by
    filter_upwards [hz n] with r hr
    rw [hr]
  obtain ⟨hi,hin,hl⟩ := weighted_limit R hc hB hb z a hw η hη
  refine ⟨hi.congr he.symm,fun n => (hin n).congr (hen n).symm,?_⟩
  simpa only [integral_congr_ae he, integral_congr_ae (hen _)] using hl

private lemma integral_four {μ : Measure ℝ}
    {p l e c : ℝ → ℝ} (hp : Integrable p μ) (hl : Integrable l μ)
    (he : Integrable e μ) (hc : Integrable c μ) :
    (∫ r, p r + (l r-e r-c r) ∂μ) =
      (∫ r, p r ∂μ) + ((∫ r, l r ∂μ)-(∫ r, e r ∂μ)-(∫ r, c r ∂μ)) := by
  have h1 := integral_sub hl he
  have h2 := integral_sub (hl.sub he) hc
  have h3 := integral_add hp ((hl.sub he).sub hc)
  simp only [Pi.sub_apply] at h1 h2 h3
  rw [h1] at h2
  rw [h2] at h3
  exact h3

private lemma four_term_identity_limit {μ : Measure ℝ}
    (p l e c : ℝ → ℝ) (pn ln en cn : ℕ → ℝ → ℝ)
    (hp : Integrable p μ) (hl : Integrable l μ) (he : Integrable e μ) (hc : Integrable c μ)
    (hn : ∀ n, Integrable (pn n) μ ∧ Integrable (ln n) μ ∧
      Integrable (en n) μ ∧ Integrable (cn n) μ)
    (hpl : Tendsto (fun n => ∫ r, pn n r ∂μ) atTop (𝓝 (∫ r, p r ∂μ)))
    (hll : Tendsto (fun n => ∫ r, ln n r ∂μ) atTop (𝓝 (∫ r, l r ∂μ)))
    (hel : Tendsto (fun n => ∫ r, en n r ∂μ) atTop (𝓝 (∫ r, e r ∂μ)))
    (hcl : Tendsto (fun n => ∫ r, cn n r ∂μ) atTop (𝓝 (∫ r, c r ∂μ)))
    (hz : ∀ n, (∫ r, pn n r + (ln n r - en n r - cn n r) ∂μ) = 0) :
    Integrable (fun r => p r + (l r-e r-c r)) μ ∧
      (∫ r, p r + (l r-e r-c r) ∂μ) = 0 := by
  refine ⟨hp.add ((hl.sub he).sub hc),?_⟩
  have hnz (n : ℕ) : (∫ r, pn n r ∂μ) +
      ((∫ r, ln n r ∂μ) - (∫ r, en n r ∂μ) - (∫ r, cn n r ∂μ)) = 0 := by
    exact (integral_four (hn n).1 (hn n).2.1 (hn n).2.2.1 (hn n).2.2.2).symm.trans (hz n)
  have hlim := hpl.add ((hll.sub hel).sub hcl)
  have hv := tendsto_nhds_unique hlim (show Tendsto
    (fun n => (∫ r, pn n r ∂μ) +
      ((∫ r, ln n r ∂μ)-(∫ r, en n r ∂μ)-(∫ r, cn n r ∂μ))) atTop (𝓝 0) from
      by simpa only [hnz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  exact (integral_four hp hl he hc).trans hv



open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma energy_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : K) (a : TensorH1Compl g₀ 0 0) :
    let T := scalarH1MetricEquiv g₀ (g t) (hb t t.property)
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    Integrable (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (gradFun (g t) ψ x)) (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyEnergy g₀ g hb t a b =
      ∫ x, (g t).inner x (scalarGlobalGradient (g t) (T a) x)
        (gradFun (g t) ψ x) ∂riemannianVolumeMeasure I M (g t) := by
  intro T b
  let bq := smoothToTensorH1Compl (g t) 0 0 ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have hp := scalarGlobalGradient_pairing (g t) (T a) bq
  have hc := scalarGlobalGradient_apply_core (g t) ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have he : (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (scalarGlobalGradient (g t) bq x)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x) (gradFun (g t) ψ x)) := by
    filter_upwards [hc] with x hx
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      congrArg (fun v : E => (g t).inner x (scalarGlobalGradient (g t) (T a) x) v) hx
  refine ⟨hp.1.congr he, ?_⟩
  change scalarMinimalEnergy (g t) (T a) (T b) = _
  rw [show T b = bq from scalarH1MetricEquiv_ofScalar g₀ (g t) (hb t t.property) ψ hψ hψc]
  change ⟪T a, bq⟫_ℝ - ⟪scalarH1ToL2 (g t) (T a), scalarH1ToL2 (g t) bq⟫_ℝ = _
  rw [hp.2, add_sub_cancel_left]
  exact integral_congr_ae he

omit [I.Boundaryless] in
private lemma source_test_map
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
    ∃ B : ℝ, 0 ≤ B ∧ ∃ S : ℝ → L →L[ℝ] ℝ,
      Continuous (fun p : ℝ × L => S p.1 p.2) ∧
      (∀ r f, |S r f| ≤ B * ‖f‖) ∧
      ∀ r f, Integrable (fun x => f x * ψ x)
          (riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) ∧
        S r f = ∫ x, f x * ψ x
          ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r)) := by
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let pt := projIcc lo hi hlt.le
  have hψp : MemLp ψ 2 μ₀ := by
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      SmoothCcTensor.memLp_scalar0 g₀ (SmoothCcTensor.ofScalar g₀ ψ hψ hψc) 2
  let fψ := hψp.toLp ψ
  let J := fun r => (scalarMetricMassEquiv g₀ g hb (pt r)).toContinuousLinearMap
  let S := fun r => (J r).flip fψ
  let c := Real.sqrt (C ^ Module.finrank ℝ E)
  refine ⟨c * ‖fψ‖,mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),S,?_,?_,?_⟩
  · exact (((scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1.comp
      ((continuous_projIcc (h := hlt.le)).prodMap continuous_id)).clm_apply continuous_const)
  · intro r f
    change |J r f fψ| ≤ _
    calc
      _ ≤ ‖J r‖ * ‖f‖ * ‖fψ‖ := by simpa only [Real.norm_eq_abs] using (J r).le_opNorm₂ f fψ
      _ ≤ c * ‖f‖ * ‖fψ‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (scalarMetricMassEquiv_bounds g₀ g hb (pt r)).1
          (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  · intro r f
    have hv : riemannianVolumeMeasure I M (g (pt r)) ≤ ENNReal.ofReal c • μ₀ :=
      volumeMeasure_le g₀ (g (pt r)) (lt_of_lt_of_le zero_lt_one (hb _ (pt r).property).1)
        (fun x v => ((hb _ (pt r).property).2 x (mem_univ x) v).2)
    have he : (fun x => f x * fψ x) =ᵐ[riemannianVolumeMeasure I M (g (pt r))]
        (fun x => f x * ψ x) := by
      filter_upwards [Measure.absolutelyContinuous_of_le_smul hv hψp.coeFn_toLp] with x hx
      rw [hx]
    have hp := scalarMetricMassEquiv_pair g₀ g hb (pt r) f fψ
    exact ⟨hp.1.congr he,hp.2.1.trans (integral_congr_ae he)⟩

private lemma family_test_continuous
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (b : TensorH1Compl g₀ 0 0) :
    Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 =>
      scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le p.1) p.2 b) ∧
    Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 =>
      scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le p.1) p.2 b) := by
  have hm : Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 =>
      (projIcc lo hi hlt.le p.1, (p.2, b))) :=
    ((continuous_projIcc (h := hlt.le)).comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const)
  have hc := scalarMetricFamilyForms_continuous g₀ hg hKD hb
  constructor
  · exact Continuous.comp
      (g := fun p : Icc lo hi × (TensorH1Compl g₀ 0 0 × TensorH1Compl g₀ 0 0) =>
        scalarMetricFamilyMass g₀ g hb p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × TensorH1Compl g₀ 0 0 => (projIcc lo hi hlt.le p.1, (p.2, b)))
      hc.1 hm
  · exact Continuous.comp
      (g := fun p : Icc lo hi × (TensorH1Compl g₀ 0 0 × TensorH1Compl g₀ 0 0) =>
        scalarMetricFamilyEnergy g₀ g hb p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × TensorH1Compl g₀ 0 0 => (projIcc lo hi hlt.le p.1, (p.2, b)))
      hc.2 hm

private lemma test_maps
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
    let X := TensorH1Compl g₀ 0 0
    let pt := projIcc lo hi hlt.le
    let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
    let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    let T := fun t : Icc lo hi => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
    ∃ BM BR BL : ℝ, 0 ≤ BM ∧ 0 ≤ BR ∧ 0 ≤ BL ∧
      ∃ P Q R : ℝ → X →L[ℝ] ℝ, ∃ S : ℝ → L →L[ℝ] ℝ,
      Continuous (fun p : ℝ × X => P p.1 p.2) ∧
      Continuous (fun p : ℝ × X => Q p.1 p.2) ∧
      Continuous (fun p : ℝ × X => R p.1 p.2) ∧
      Continuous (fun p : ℝ × L => S p.1 p.2) ∧
      (∀ r a, |P r a| ≤ BM * ‖a‖) ∧ (∀ r a, |Q r a| ≤ BM * ‖a‖) ∧
      (∀ r a, |R r a| ≤ BR * ‖a‖) ∧ (∀ r f, |S r f| ≤ BL * ‖f‖) ∧
      (∀ r a,
        Integrable (fun x => scalarH1ToL2 g₀ a x * ψ x) (μ r) ∧
        P r a = ∫ x, scalarH1ToL2 g₀ a x * ψ x ∂μ r ∧
        Integrable (fun x => (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) a) x) (gradFun (g (pt r)) ψ x)) (μ r) ∧
        Q r a = ∫ x, (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) a) x) (gradFun (g (pt r)) ψ x) ∂μ r ∧
        Q r a = scalarMetricFamilyEnergy g₀ g hb (pt r) a bψ ∧
        Integrable (fun x => metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ a x * ψ x) (μ r) ∧
        R r a = ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ a x * ψ x ∂μ r) ∧
      (∀ r f, Integrable (fun x => f x * ψ x) (μ r) ∧ S r f = ∫ x, f x * ψ x ∂μ r) := by
  intro L X pt μ bψ T
  obtain ⟨BR,R0,hBR,hphys,hRc,_,_,_,_⟩ :=
    scalarMetricCompactTest g₀ hg hlt hKD hb hpde ψ hψ hψc
  obtain ⟨BL,hBL,S,hSc,hSb,hSp⟩ := source_test_map g₀ hg hlt hKD hb ψ hψ hψc
  let BM := Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖bψ‖
  have hC : 0 ≤ C := le_trans zero_le_one (hb lo (left_mem_Icc.mpr hlt.le)).1
  have hBM : 0 ≤ BM := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) (norm_nonneg _)
  let P := fun r => (scalarMetricFamilyMass g₀ g hb (pt r)).flip bψ
  let Q := fun r => (scalarMetricFamilyEnergy g₀ g hb (pt r)).flip bψ
  let R := fun r => -R0 (pt r)
  refine ⟨BM,BR,BL,hBM,hBR,hBL,P,Q,R,S,?_,?_,?_,hSc,?_,?_,?_,hSb,?_,hSp⟩
  · exact (family_test_continuous g₀ hg hlt hKD hb bψ).1
  · exact (family_test_continuous g₀ hg hlt hKD hb bψ).2
  · exact (hRc.comp ((continuous_projIcc (h := hlt.le)).prodMap continuous_id)).neg
  · intro r a
    simpa only [P,ContinuousLinearMap.flip_apply,BM,mul_assoc,mul_left_comm,mul_comm] using
      (scalarMetricFamilyForms_bound g₀ g hb (pt r) a bψ).1
  · intro r a
    simpa only [Q,ContinuousLinearMap.flip_apply,BM,mul_assoc,mul_left_comm,mul_comm] using
      (scalarMetricFamilyForms_bound g₀ g hb (pt r) a bψ).2
  · intro r a
    simpa only [R,neg_apply,abs_neg] using (hphys (pt r) a).2.2.2.2
  · intro r a
    have he := energy_physical g₀ g hb ψ hψ hψc (pt r) a
    refine ⟨(hphys (pt r) a).1,(hphys (pt r) a).2.1,he.1,he.2,rfl,
      (hphys (pt r) a).2.2.1,?_⟩
    change -(R0 (pt r) a) = _
    rw [(hphys (pt r) a).2.2.2.1,neg_neg]

private lemma compact_test_closure
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
    ∀ (F : ℕ → Lp L 2 ν) (V : ℕ → Lp X 2 ν) (u : ℕ → K → L),
      (∀ n, (fun r => u n (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V n r))) →
      (∀ n, ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u n (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F n r x * ψ x ∂μ r) - e (pt r) (V n r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0) →
      ∀ (Flim : Lp L 2 ν) (Vlim : Lp X 2 ν),
        (∀ ℓ : Lp L 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (F n)) atTop (𝓝 (ℓ Flim))) →
        (∀ ℓ : Lp X 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (V n)) atTop (𝓝 (ℓ Vlim))) →
        ∀ b : Lp L 2 ν,
        (∀ᵐ r ∂ν, (fun x => b r x) =ᵐ[μ₀]
          (fun x => ρ x * scalarH1ToL2 g₀ (Vlim r) x)) →
        ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
          let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
          let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
          let w := fun r => scalarH1ToL2 g₀ (Vlim r)
          let P := fun r => ∫ x, w r x * ψ x ∂μ r
          let Load := fun r => ∫ x, Flim r x * ψ x ∂μ r
          let Energy := fun r => ∫ x, (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
            (gradFun (g (pt r)) ψ x) ∂μ r
          let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * w r x * ψ x ∂μ r
          let Pn := fun n r => ∫ x, u n (pt r) x * ψ x ∂μ r
          let Ln := fun n r => ∫ x, F n r x * ψ x ∂μ r
          let En := fun n r => e (pt r) (V n r) bψ
          let Rn := fun n r => ∫ x, metricScalarAt (g (pt r)) x *
            scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
          (∀ r : ℝ,
            Integrable (fun x => w r x * ψ x) (μ r) ∧
            Integrable (fun x => Flim r x * ψ x) (μ r) ∧
            Integrable (fun x => (g (pt r)).inner x
              (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
              (gradFun (g (pt r)) ψ x)) (μ r) ∧
            Integrable (fun x => metricScalarAt (g (pt r)) x * w r x * ψ x) (μ r) ∧
            e (pt r) (Vlim r) bψ = Energy r) ∧
          Integrable P ν ∧ Integrable Load ν ∧ Integrable Energy ν ∧ Integrable Curv ν ∧
          (∀ n, Integrable (Pn n) ν ∧ Integrable (Ln n) ν ∧
            Integrable (En n) ν ∧ Integrable (Rn n) ν) ∧
          (tsupport ψ ⊆ {x | ρ x = 1} →
            (∀ᵐ r ∂ν, Integrable (fun x => b r x * ψ x) (μ r) ∧
              (∫ x, b r x * ψ x ∂μ r) = P r)) ∧
          ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
            tsupport η ⊆ Ioo lo hi →
            Integrable (fun r => deriv η r * P r) ν ∧
            Integrable (fun r => η r * Load r) ν ∧
            Integrable (fun r => η r * Energy r) ν ∧
            Integrable (fun r => η r * Curv r) ν ∧
            (∀ n, Integrable (fun r => deriv η r * Pn n r) ν ∧
              Integrable (fun r => η r * Ln n r) ν ∧
              Integrable (fun r => η r * En n r) ν ∧
              Integrable (fun r => η r * Rn n r) ν) ∧
            Tendsto (fun n => ∫ r, deriv η r * Pn n r ∂ν) atTop
              (𝓝 (∫ r, deriv η r * P r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Ln n r ∂ν) atTop
              (𝓝 (∫ r, η r * Load r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * En n r ∂ν) atTop
              (𝓝 (∫ r, η r * Energy r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Rn n r ∂ν) atTop
              (𝓝 (∫ r, η r * Curv r ∂ν)) ∧
            Integrable (fun r => deriv η r * P r + η r * (Load r-Energy r-Curv r)) ν ∧
            (∫ r, deriv η r * P r + η r * (Load r-Energy r-Curv r) ∂ν) = 0
 := by
  intro μ₀ L X K ν pt μ e F V u hae hw Flim Vlim hF hV b hbae ψ hψ hψc
  dsimp only
  let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let w := fun r => scalarH1ToL2 g₀ (Vlim r)
  let P := fun r => ∫ x, w r x * ψ x ∂μ r
  let Load := fun r => ∫ x, Flim r x * ψ x ∂μ r
  let Energy := fun r => ∫ x, (g (pt r)).inner x
    (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
    (gradFun (g (pt r)) ψ x) ∂μ r
  let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * w r x * ψ x ∂μ r
  let Pn := fun n r => ∫ x, u n (pt r) x * ψ x ∂μ r
  let Ln := fun n r => ∫ x, F n r x * ψ x ∂μ r
  let En := fun n r => e (pt r) (V n r) bψ
  let Rn := fun n r => ∫ x, metricScalarAt (g (pt r)) x *
    scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
  obtain ⟨BM,BR,BL,hBM,hBR,hBL,Pm,Qm,Rm,Sm,hPc,hQc,hRc,hSc,hPb,hQb,hRb,hSb,hp,hs⟩ :=
    test_maps g₀ hg hlt hKD hb hpde ψ hψ hψc
  have hPe : P =ᵐ[ν] (fun r => Pm r (Vlim r)) := ae_of_all _ fun r => (hp r (Vlim r)).2.1.symm
  have hLe : Load =ᵐ[ν] (fun r => Sm r (Flim r)) := ae_of_all _ fun r => (hs r (Flim r)).2.symm
  have hEe : Energy =ᵐ[ν] (fun r => Qm r (Vlim r)) :=
    ae_of_all _ fun r => (hp r (Vlim r)).2.2.2.1.symm
  have hCe : Curv =ᵐ[ν] (fun r => Rm r (Vlim r)) :=
    ae_of_all _ fun r => (hp r (Vlim r)).2.2.2.2.2.2.symm
  have hPne (n : ℕ) : Pn n =ᵐ[ν] (fun r => Pm r (V n r)) := by
    filter_upwards [hae n] with r hr
    change (∫ x, u n (pt r) x * ψ x ∂μ r) = _
    rw [hr]
    exact (hp r (V n r)).2.1.symm
  have hLne (n : ℕ) : Ln n =ᵐ[ν] (fun r => Sm r (F n r)) :=
    ae_of_all _ fun r => (hs r (F n r)).2.symm
  have hEne (n : ℕ) : En n =ᵐ[ν] (fun r => Qm r (V n r)) :=
    ae_of_all _ fun r => (hp r (V n r)).2.2.2.2.1.symm
  have hRne (n : ℕ) : Rn n =ᵐ[ν] (fun r => Rm r (V n r)) :=
    ae_of_all _ fun r => (hp r (V n r)).2.2.2.2.2.2.symm
  have hpw := weighted_limit_ae Pm hPc hBM hPb V Vlim hV Pn P hPne hPe
  have hlw := weighted_limit_ae Sm hSc hBL hSb F Flim hF Ln Load hLne hLe
  have hew := weighted_limit_ae Qm hQc hBM hQb V Vlim hV En Energy hEne hEe
  have hrw := weighted_limit_ae Rm hRc hBR hRb V Vlim hV Rn Curv hRne hCe
  have hpi : Integrable P ν := by simpa only [one_mul] using (hpw (fun _ => 1) continuousOn_const).1
  have hli : Integrable Load ν :=
    by simpa only [one_mul] using (hlw (fun _ => 1) continuousOn_const).1
  have hei : Integrable Energy ν :=
    by simpa only [one_mul] using (hew (fun _ => 1) continuousOn_const).1
  have hri : Integrable Curv ν :=
    by simpa only [one_mul] using (hrw (fun _ => 1) continuousOn_const).1
  refine ⟨?_,hpi,hli,hei,hri,?_,?_,?_⟩
  · intro r
    exact ⟨(hp r (Vlim r)).1,(hs r (Flim r)).1,(hp r (Vlim r)).2.2.1,
      (hp r (Vlim r)).2.2.2.2.2.1,
      ((hp r (Vlim r)).2.2.2.2.1).symm.trans (hp r (Vlim r)).2.2.2.1⟩
  · intro n
    exact ⟨by simpa only [one_mul] using (hpw (fun _ => 1) continuousOn_const).2.1 n,
      by simpa only [one_mul] using (hlw (fun _ => 1) continuousOn_const).2.1 n,
      by simpa only [one_mul] using (hew (fun _ => 1) continuousOn_const).2.1 n,
      by simpa only [one_mul] using (hrw (fun _ => 1) continuousOn_const).2.1 n⟩
  · intro hplateau
    filter_upwards [hbae] with r hr
    have hv : μ r ≤ ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • μ₀ :=
      volumeMeasure_le g₀ (g (pt r)) (lt_of_lt_of_le zero_lt_one (hb _ (pt r).property).1)
        (fun x v => ((hb _ (pt r).property).2 x (mem_univ x) v).2)
    have he : (fun x => b r x * ψ x) =ᵐ[μ r] (fun x => w r x * ψ x) := by
      filter_upwards [Measure.absolutelyContinuous_of_le_smul hv hr] with x hx
      by_cases hz : ψ x = 0
      · simp only [hz,mul_zero]
      · rw [hx,show ρ x = 1 from hplateau (subset_tsupport ψ hz),one_mul]
    exact ⟨(hp r (Vlim r)).1.congr he.symm,integral_congr_ae he⟩
  · intro η hη hηc hηs
    have hdc : ContinuousOn (deriv η) K := (hη.continuous_deriv (by norm_cast)).continuousOn
    obtain ⟨hpd,hpnd,hpl⟩ := hpw (deriv η) hdc
    obtain ⟨hlη,hlnη,hll⟩ := hlw η hη.continuous.continuousOn
    obtain ⟨heη,henη,hel⟩ := hew η hη.continuous.continuousOn
    obtain ⟨hrη,hrnη,hrl⟩ := hrw η hη.continuous.continuousOn
    have hni (n : ℕ) := And.intro (hpnd n) (And.intro (hlnη n) (And.intro (henη n) (hrnη n)))
    have hz (n : ℕ) : (∫ r, deriv η r * Pn n r +
        (η r * Ln n r - η r * En n r - η r * Rn n r) ∂ν) = 0 := by
      simpa only [mul_sub] using (hw n ψ hψ hψc η hη hηc hηs).2
    obtain ⟨hii,hzero⟩ := four_term_identity_limit
      (fun r => deriv η r * P r) (fun r => η r * Load r)
      (fun r => η r * Energy r) (fun r => η r * Curv r)
      (fun n r => deriv η r * Pn n r) (fun n r => η r * Ln n r)
      (fun n r => η r * En n r) (fun n r => η r * Rn n r)
      hpd hlη heη hrη hni hpl hll hel hrl hz
    exact ⟨hpd,hlη,heη,hrη,hni,hpl,hll,hel,hrl,
      by simpa only [mul_sub] using hii,by simpa only [mul_sub] using hzero⟩


private abbrev localCompactWeakLimitConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (_hρc : HasCompactSupport ρ) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |ρ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x)) ≤ B,
    let Lρ := scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad
    let Kρ : X →L[ℝ] L := (scalarH1ToL2 g₀).comp Lρ
    IsCompactOperator Kρ ∧
    ∀ (F : ℕ → Lp L 2 ν) (V : ℕ → Lp X 2 ν) (u : ℕ → K → L),
      (∀ n, ∀ b : L, Continuous (fun t => ⟪u n t, b⟫_ℝ)) →
      (∀ n, (fun r => u n (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V n r))) →
      (∀ n, ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u n (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F n r x * ψ x ∂μ r) - e (pt r) (V n r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0) →
      ∀ R : ℝ, 0 ≤ R → (∀ n, ‖F n‖^2 + ‖V n‖^2 ≤ R^2) →
      ∃ (σ : ℕ → ℕ) (b : Lp L 2 ν)
        (Flim : Lp L 2 ν) (Vlim : Lp X 2 ν),
        StrictMono σ ∧ ‖Flim‖ ≤ R ∧ ‖Vlim‖ ≤ R ∧
        (∀ ℓ : Lp L 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (F (σ n))) atTop (𝓝 (ℓ Flim))) ∧
        (∀ ℓ : Lp X 2 ν →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (V (σ n))) atTop (𝓝 (ℓ Vlim))) ∧
        b = Kρ.compLp Vlim ∧ ‖b‖ ≤ ‖Kρ‖ * R ∧
        (∀ᵐ r ∂ν, (fun x => b r x) =ᵐ[μ₀]
          (fun x => ρ x * scalarH1ToL2 g₀ (Vlim r) x)) ∧
        (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, x ∉ tsupport ρ → b r x = 0) ∧
        Tendsto (fun n => Kρ.compLp (V (σ n))) atTop (𝓝 b) ∧
        (let err := fun n r x => ρ x * u (σ n) (pt r) x - b r x
         let Err₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
         let Err := fun n r => ∫ x, (err n r x)^2 ∂μ r
         (∀ n,
           (∀ r : ℝ,
             MemLp (err n r) 2 μ₀ ∧ MemLp (err n r) 2 (μ r) ∧
             Integrable (fun x => (err n r x)^2) μ₀ ∧
             Integrable (fun x => (err n r x)^2) (μ r) ∧
             0 ≤ Err₀ n r ∧ 0 ≤ Err n r) ∧
           Integrable (Err₀ n) ν ∧ Integrable (Err n) ν ∧
           ‖Kρ.compLp (V (σ n)) - b‖^2 = ∫ r, Err₀ n r ∂ν) ∧
         Tendsto (fun n => ∫ r, Err₀ n r ∂ν) atTop (𝓝 0) ∧
         Tendsto (fun n => ∫ r, Err n r ∂ν) atTop (𝓝 0)) ∧
        ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
          let bψ := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
          let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
          let w := fun r => scalarH1ToL2 g₀ (Vlim r)
          let P := fun r => ∫ x, w r x * ψ x ∂μ r
          let Load := fun r => ∫ x, Flim r x * ψ x ∂μ r
          let Energy := fun r => ∫ x, (g (pt r)).inner x
            (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
            (gradFun (g (pt r)) ψ x) ∂μ r
          let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * w r x * ψ x ∂μ r
          let Pn := fun n r => ∫ x, u (σ n) (pt r) x * ψ x ∂μ r
          let Ln := fun n r => ∫ x, F (σ n) r x * ψ x ∂μ r
          let En := fun n r => e (pt r) (V (σ n) r) bψ
          let Rn := fun n r => ∫ x, metricScalarAt (g (pt r)) x *
            scalarH1ToL2 g₀ (V (σ n) r) x * ψ x ∂μ r
          (∀ r : ℝ,
            Integrable (fun x => w r x * ψ x) (μ r) ∧
            Integrable (fun x => Flim r x * ψ x) (μ r) ∧
            Integrable (fun x => (g (pt r)).inner x
              (scalarGlobalGradient (g (pt r)) (T (pt r) (Vlim r)) x)
              (gradFun (g (pt r)) ψ x)) (μ r) ∧
            Integrable (fun x => metricScalarAt (g (pt r)) x * w r x * ψ x) (μ r) ∧
            e (pt r) (Vlim r) bψ = Energy r) ∧
          Integrable P ν ∧ Integrable Load ν ∧ Integrable Energy ν ∧ Integrable Curv ν ∧
          (∀ n, Integrable (Pn n) ν ∧ Integrable (Ln n) ν ∧
            Integrable (En n) ν ∧ Integrable (Rn n) ν) ∧
          (tsupport ψ ⊆ {x | ρ x = 1} →
            (∀ᵐ r ∂ν, Integrable (fun x => b r x * ψ x) (μ r) ∧
              (∫ x, b r x * ψ x ∂μ r) = P r)) ∧
          ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
            tsupport η ⊆ Ioo lo hi →
            Integrable (fun r => deriv η r * P r) ν ∧
            Integrable (fun r => η r * Load r) ν ∧
            Integrable (fun r => η r * Energy r) ν ∧
            Integrable (fun r => η r * Curv r) ν ∧
            (∀ n, Integrable (fun r => deriv η r * Pn n r) ν ∧
              Integrable (fun r => η r * Ln n r) ν ∧
              Integrable (fun r => η r * En n r) ν ∧
              Integrable (fun r => η r * Rn n r) ν) ∧
            Tendsto (fun n => ∫ r, deriv η r * Pn n r ∂ν) atTop
              (𝓝 (∫ r, deriv η r * P r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Ln n r ∂ν) atTop
              (𝓝 (∫ r, η r * Load r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * En n r ∂ν) atTop
              (𝓝 (∫ r, η r * Energy r ∂ν)) ∧
            Tendsto (fun n => ∫ r, η r * Rn n r ∂ν) atTop
              (𝓝 (∫ r, η r * Curv r ∂ν)) ∧
            Integrable (fun r => deriv η r * P r + η r * (Load r-Energy r-Curv r)) ν ∧
            (∫ r, deriv η r * P r + η r * (Load r-Energy r-Curv r) ∂ν) = 0

/-- A bounded family of scalar weak evolutions has one refined local strong limit whose
native weak source and H¹ field satisfy every physical compact-test equation. -/
theorem scalarWeakEvolutionLocalCompactWeakLimit
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ) :
    localCompactWeakLimitConclusion g₀ hg hlt hKD hb hpde ρ hρ hρc := by
  unfold localCompactWeakLimitConclusion
  dsimp only
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  obtain ⟨A,B,hA,hB,ha,hgrad,hcompact,hfamily⟩ :=
    scalarWeakEvolutionLocalCompactness g₀ hg hlt hKD hb hpde ρ hρ hρc
  let Kρ : X →L[ℝ] L := (scalarH1ToL2 g₀).comp
    (scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad)
  refine ⟨A,B,hA,hB,ha,hgrad,hcompact,?_⟩
  intro F V u huc hae hw R hR hbound
  obtain ⟨σ₀,b,hσ₀,hbn,hsupp,hstrong,herrors⟩ := hfamily F V u huc hae hw R hR hbound
  have hVn (n : ℕ) : ‖V n‖ ≤ R := by nlinarith [hbound n,sq_nonneg ‖F n‖]
  have hFn (n : ℕ) : ‖F n‖ ≤ R := by nlinarith [hbound n,sq_nonneg ‖V n‖]
  obtain ⟨τ,Vlim,Flim,hτ,hVnorm,hFnorm,hVweak,hFweak,hbident⟩ :=
    weak_refinement (Kρ.compLpL 2 ν) V F hR hVn hFn σ₀ b hstrong
  let σ := σ₀ ∘ τ
  have hbae : ∀ᵐ r ∂ν, (fun x => b r x) =ᵐ[μ₀]
      (fun x => ρ x * scalarH1ToL2 g₀ (Vlim r) x) := by
    change b = Kρ.compLp Vlim at hbident
    rw [hbident]
    filter_upwards [Kρ.coeFn_compLp Vlim] with r hr
    rw [hr]
    obtain ⟨hm,he⟩ := scalarH1Mul_scalar g₀ ρ hρ A B hA hB ha hgrad (Vlim r)
    change Kρ (Vlim r) = hm.toLp _ at he
    rw [he]
    exact hm.coeFn_toLp
  refine ⟨σ,b,Flim,Vlim,hσ₀.comp hτ,hFnorm,hVnorm,hFweak,hVweak,hbident,hbn,
    hbae,hsupp,hstrong.comp hτ.tendsto_atTop,?_,?_⟩
  · exact ⟨fun n => herrors.1 (τ n),herrors.2.1.comp hτ.tendsto_atTop,
      herrors.2.2.comp hτ.tendsto_atTop⟩
  · exact compact_test_closure g₀ hg hlt hKD hb hpde ρ
      (fun n => F (σ n)) (fun n => V (σ n)) (fun n => u (σ n))
      (fun n => hae (σ n)) (fun n => hw (σ n)) Flim Vlim hFweak hVweak b hbae


end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
