/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardTimeLimit

/-! # Upper bounds for the physical squared forward quotients -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- With the later physical volume, the squared time quotients admit
integrable upper bounds with a sharp limit for every good pair. -/
def nativeForwardMajorization {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (f : ℝ → M → ℝ) : Prop :=
  let g := fun t => S.family.metric (c - T + t)
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let K := F.curvatureConstant
  let w := fun t : ℝ => Real.exp (-K * t)
  let G := fun t => ∫ x, normGradSqFun (g t) (f t) x ∂μ t
  let W := fun t => ∫ x, (2 * ricciTensor (g t) x (gradFun (g t) (f t) x)
    (gradFun (g t) (f t) x) - metricScalarAt (g t) x * normGradSqFun (g t) (f t) x) ∂μ t
  IntegrableOn W (Icc 0 T) ∧
    ∃ A ⊆ Ioo (0 : ℝ) T, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ A) ∧
    ∀ a ∈ A, ∀ b ∈ A, a < b → ∃ J : ℝ → ℝ → ℝ,
      (∀ h ∈ Ioo 0 (T - b), IntegrableOn (J h) (Icc a b) ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          w (t + h) * (∫ x, (u (pt (t + h)) x - u (pt t) x) ^ 2 ∂μ (t + h)) / h ^ 2 ≤
            J h t) ∧
      Tendsto (fun h => ∫ t in a..b, J h t) (𝓝[>] 0)
        (𝓝 ((w a * G a - w b * G b + ∫ t in a..b, w t * (W t - K * G t)) / 2))

/-- No spatial boundary derivative of the representative is assumed. -/
def nativeForwardMajorantContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u f),
      nativeForwardPhysicalBalance S hT F V u f →
      nativeForwardFixedVariation S hT F → nativeForwardSliceEstimate S hT F V u →
      nativeForwardTimeRemainder T (fun r =>
        Real.exp (-F.curvatureConstant * r) *
          ∫ x, normGradSqFun (S.family.metric (c - T + r)) (f r) x
            ∂riemannianVolumeMeasure I M (S.family.metric (c - T + r))) →
      nativeForwardMajorization S hT F u f

section Averaging
variable {X : Type*} [NormedAddCommGroup X] {T C : ℝ}

private def fixedRemainder (A : ℝ → X → ℝ) (v : ℝ → X) (h t : ℝ) : ℝ :=
  ((∫ r in t..t + h, A r (v t)) - h * A t (v t)) / h ^ 2

private lemma fixed_measurable {A : ℝ → X → ℝ} (hc : Continuous (Function.uncurry A))
    {v : ℝ → X} (hv : AEStronglyMeasurable v (volume.restrict (Icc 0 T))) (h : ℝ) :
    AEStronglyMeasurable (fixedRemainder A v h) (volume.restrict (Icc 0 T)) := by
  let B := fun (p : ℝ × X) r => A (r + p.1) p.2
  have hB : Continuous (Function.uncurry B) :=
    hc.comp ((continuous_snd.add continuous_fst.fst).prodMk continuous_fst.snd)
  have hi : Continuous (fun p : ℝ × X => ∫ r in (0 : ℝ)..h, B p r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hB 0 h
  have hJ := (hi.sub ((continuous_const (y := h)).mul hc)).div_const (h ^ 2)
  have h₀ := hJ.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hv)
  refine h₀.congr (ae_of_all _ fun t => ?_)
  change ((∫ r in (0 : ℝ)..h, A (r + t) (v t)) - h * A t (v t)) / h ^ 2 = _
  rw [intervalIntegral.integral_comp_add_right (fun r => A r (v t)) t,
    zero_add, add_comm h, fixedRemainder]

private lemma fixed_bound {A : ℝ → X → ℝ} (hc : Continuous (Function.uncurry A))
    (hl : ∀ (z : X) t, t ∈ Icc (0 : ℝ) T → ∀ r ∈ Icc (0 : ℝ) T,
      |A r z - A t z| ≤ C * ‖z‖ ^ 2 * |r - t|) (hC : 0 ≤ C)
    (v : ℝ → X) {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hg : t + h ≤ T) :
    ‖fixedRemainder A v h t‖ ≤ C * ‖v t‖ ^ 2 := by
  have he := le_add_of_nonneg_right (a := t) hh.le
  have hi : IntervalIntegrable (fun r => A r (v t)) volume t (t + h) :=
    (hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
    (f := fun r => A r (v t) - A t (v t)) (C := C * ‖v t‖ ^ 2 * h) (by
      intro r hr
      rw [uIoc_of_le he] at hr
      rw [Real.norm_eq_abs]
      refine (hl (v t) t ⟨ht, he.trans hg⟩ r ⟨ht.trans hr.1.le, hr.2.trans hg⟩).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
      exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity))
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, abs_of_pos hh] at hb
  rw [fixedRemainder, norm_div, Real.norm_eq_abs (h ^ 2), abs_of_nonneg (sq_nonneg h),
    div_le_iff₀ (by positivity : 0 < h ^ 2)]
  exact hb.trans_eq (by ring)

private lemma fixed_action {A : ℝ → X → ℝ} (hc : Continuous (Function.uncurry A))
    (hl : ∀ (z : X) t, t ∈ Icc (0 : ℝ) T → ∀ r ∈ Icc (0 : ℝ) T,
      |A r z - A t z| ≤ C * ‖z‖ ^ 2 * |r - t|) (hC : 0 ≤ C)
    {v : ℝ → X} (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (d : ℝ → ℝ) (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (fun r => A r (v t)) (d t) t) :
    IntegrableOn d (Icc 0 T) ∧
    ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, a < b →
      (∀ h ∈ Ioo 0 (T - b), IntegrableOn (fixedRemainder A v h) (Icc a b)) ∧
      Tendsto (fun h => ∫ t in a..b, fixedRemainder A v h t) (𝓝[>] 0)
        (𝓝 ((∫ t in a..b, d t) / 2)) := by
  let B := fixedRemainder A v
  have hm (h : ℝ) := fixed_measurable hc hv.aestronglyMeasurable h
  have hi : IntegrableOn (fun t => C * ‖v t‖ ^ 2) (Icc 0 T) :=
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul C
  have hlim : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Tendsto (fun h => B h t) (𝓝[>] 0) (𝓝 (d t / 2)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hd] with t ht hdt
    exact native_forward_time_limit.1 _ t _ hdt
      ⟨T, ht.2, (hc.comp (continuous_id.prodMk continuous_const)).continuousOn⟩
  constructor
  · have hdi : IntegrableOn (fun t => d t / 2) (Icc 0 T) := by
      refine hi.mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] 0) hm hlim) ?_
      rw [← restrict_Ioo_eq_restrict_Icc] at hlim ⊢
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hlim] with t ht hp
      refine le_of_tendsto hp.norm ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
      exact fixed_bound hc hl hC v hh.1 ht.1.le (by linarith [hh.2])
    exact (hdi.mul_const 2).congr (ae_of_all _ fun t =>
      div_mul_cancel₀ (d t) (by norm_num : (2 : ℝ) ≠ 0))
  intro a ha b hb hab
  have hs : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha.1.le hb.2.le
  have hbd (h : ℝ) (hh : h ∈ Ioo 0 (T - b)) :
      ∀ᵐ t ∂volume.restrict (Icc a b), ‖B h t‖ ≤ C * ‖v t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact fixed_bound hc hl hC v hh.1 (hs ht).1 (by linarith [hh.2, ht.2])
  have hm' (h) := (hm h).mono_measure (Measure.restrict_mono hs le_rfl)
  refine ⟨fun h hh => (hi.mono_set hs).mono' (hm' h) (hbd h hh), ?_⟩
  rw [← intervalIntegral.integral_div]
  simp only [intervalIntegral.integral_of_le hab.le, restrict_Ioc_eq_restrict_Icc]
  exact tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hm') (show ∀ᶠ h in 𝓝[>] 0, _ from
      Filter.Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hb.2)) hbd)
    (hi.mono_set hs) (ae_restrict_of_ae_restrict_of_subset hs hlim)

end Averaging

private lemma split_upper {X : Type*} {T t h : ℝ} (ht : 0 ≤ t)
    (hh : 0 < h) (hr : t + h ≤ T) {A : ℝ → X → ℝ}
    (hc : ∀ z, Continuous (fun r => A r z)) (v : ℝ → X)
    {G : ℝ → ℝ} (hi : IntegrableOn G (Icc 0 T))
    (he : ∀ᵐ r ∂volume.restrict (Icc 0 T), A r (v r) = G r) (ht' : A t (v t) = G t) :
    let P := fun r => ∫ s in (0 : ℝ)..r, G s
    (∫ r in t..t + h, (A r (v t) - A r (v r))) / h ^ 2 =
      (h * G t - (P (t + h) - P t)) / h ^ 2 + fixedRemainder A v h t := by
  intro P
  have hth := le_add_of_nonneg_right (a := t) hh.le
  have hs : Icc t (t + h) ⊆ Icc 0 T := Icc_subset_Icc ht hr
  have ha : IntervalIntegrable G volume 0 t := by
    rw [intervalIntegrable_iff', uIcc_of_le ht]
    exact hi.mono_set (Icc_subset_Icc le_rfl (hth.trans hr))
  have hb : IntervalIntegrable G volume 0 (t + h) := by
    rw [intervalIntegrable_iff', uIcc_of_le (ht.trans hth)]
    exact hi.mono_set (Icc_subset_Icc le_rfl hr)
  have hu : (∫ r in t..t + h, (A r (v t) - A r (v r))) =
      ∫ r in t..t + h, (A r (v t) - G r) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hth]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hs) he]
      with r hx using congrArg (A r (v t) - ·) hx
  rw [hu, intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) (ha.symm.trans hb),
    show (∫ r in t..t + h, G r) = P (t + h) - P t from
      (intervalIntegral.integral_interval_sub_left hb ha).symm,
    fixedRemainder, ht']
  ring

private lemma combine_upper {X : Type*} [NormedAddCommGroup X] {T C : ℝ}
    {A : ℝ → X → ℝ} (hc : Continuous (Function.uncurry A))
    (hl : ∀ (z : X) t, t ∈ Icc (0 : ℝ) T → ∀ r ∈ Icc (0 : ℝ) T,
      |A r z - A t z| ≤ C * ‖z‖ ^ 2 * |r - t|) (hC : 0 ≤ C)
    {v : ℝ → X} (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (d : ℝ → ℝ) (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (fun r => A r (v t)) (d t) t)
    (G : ℝ → ℝ) (hi : IntegrableOn G (Icc 0 T))
    (he : ∀ᵐ r ∂volume.restrict (Ioo 0 T), A r (v r) = G r)
    (hg : nativeForwardTimeRemainder T G) (Q : ℝ → ℝ → ℝ)
    (hq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ h ∈ Ioo 0 (T - t),
      Q h t ≤ (∫ r in t..t + h, (A r (v t) - A r (v r))) / h ^ 2) :
    IntegrableOn d (Icc 0 T) ∧
    ∃ U ⊆ Ioo (0 : ℝ) T, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ U) ∧
    ∀ a ∈ U, ∀ b ∈ U, a < b → ∃ J : ℝ → ℝ → ℝ,
      (∀ h ∈ Ioo 0 (T - b), IntegrableOn (J h) (Icc a b) ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), Q h t ≤ J h t) ∧
      Tendsto (fun h => ∫ t in a..b, J h t) (𝓝[>] 0)
        (𝓝 ((G a - G b + ∫ t in a..b, d t) / 2)) := by
  obtain ⟨hdi, hF⟩ := fixed_action hc hl hC hv d hd
  let P := fun t => ∫ s in (0 : ℝ)..t, G s
  let R := fun h t => (h * G t - (P (t + h) - P t)) / h ^ 2
  obtain ⟨U, hU, hu, hR⟩ := hg
  refine ⟨hdi, U, hU, hu, ?_⟩
  intro a ha b hb hab
  obtain ⟨hiR, hlR⟩ := hR a ha b hb hab
  obtain ⟨hiF, hlF⟩ := hF a (hU ha) b (hU hb) hab
  refine ⟨fun h t => R h t + fixedRemainder A v h t, ?_, ?_⟩
  · intro h hh
    refine ⟨(hiR h hh).add (hiF h hh), ?_⟩
    have hs : Icc a b ⊆ Ioo (0 : ℝ) T :=
      fun _ ht => ⟨(hU ha).1.trans_le ht.1, ht.2.trans_lt (hU hb).2⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hs he, ae_restrict_of_ae_restrict_of_subset hs hq]
      with t ht he' hq'
    have hh' : h ∈ Ioo 0 (T - t) := ⟨hh.1, by linarith [hh.2, ht.2]⟩
    rw [restrict_Ioo_eq_restrict_Icc] at he
    exact (hq' h hh').trans_eq (split_upper (A := A) (hs ht).1.le hh.1 (by linarith [hh'.2])
      (fun z => hc.comp (continuous_id.prodMk continuous_const)) v hi he he')
  rw [add_div]
  refine (hlR.add hlF).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hU hb).2)] with h hh
  symm
  apply intervalIntegral.integral_add
  · rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact hiR h hh
  · rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact hiF h hh

private lemma weighted_lipschitz {K T L : ℝ} {e : ℝ → ℝ} (hk : 0 ≤ K)
    (he : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ e t ∧ e t ≤ L)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∃ d,
      HasDerivWithinAt e d (Icc 0 T) t ∧ |d| ≤ 3 * K * e t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
    |Real.exp (-K * r) * e r - Real.exp (-K * t) * e t| ≤
      4 * K * L * |r - t| := by
  let w := fun s => Real.exp (-K * s)
  have hw (s : ℝ) : HasDerivAt w (w s * -K) s := by
    simpa only [w, mul_one] using ((hasDerivAt_id' s).const_mul (-K)).exp
  choose! d h₁ h₂ using hd
  have h₃ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun x => w x * e x) (w s * -K * e s + w s * d s) (Icc 0 T) s :=
    (hw s).hasDerivWithinAt.mul (h₁ s hs)
  have h₄ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      ‖w s * -K * e s + w s * d s‖ ≤ 4 * K * L := by
    have hpos : 0 ≤ w s := (Real.exp_pos _).le
    have hle : w s ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hs.1)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpos, abs_neg, abs_of_nonneg hk,
      abs_of_nonneg (he s hs).1]
    have h₅ := mul_le_mul_of_nonneg_left (h₂ s hs) hpos
    have h₆ := mul_le_mul_of_nonneg_right hle (mul_nonneg hk (he s hs).1)
    have h₇ := mul_le_mul_of_nonneg_left (he s hs).2 hk
    linarith only [h₅, h₆, h₇]
  simpa only [Real.norm_eq_abs, w] using
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le h₃ h₄ ht hr

private lemma recover_rate {K T : ℝ} {W G : ℝ → ℝ}
    (hi : IntegrableOn (fun t => Real.exp (-K * t) * (W t - K * G t)) (Icc 0 T))
    (hg : IntegrableOn G (Icc 0 T)) : IntegrableOn W (Icc 0 T) := by
  have hc : ContinuousOn (fun t => (Real.exp (-K * t))⁻¹) (Icc (0 : ℝ) T) := by
    simp_rw [← Real.exp_neg]
    fun_prop
  have h := (IntegrableOn.continuousOn_mul hc hi isCompact_Icc).add (hg.const_mul K)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, inv_mul_cancel_left₀ (Real.exp_ne_zero _), sub_add_cancel]

private lemma joint_weight {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {w : ℝ → ℝ} (hw : Continuous w) {pt : ℝ → P} (hp : Continuous pt)
    (e : P → X → X → ℝ)
    (he : Continuous (fun p : P × X × X => e p.1 p.2.1 p.2.2)) :
    Continuous (Function.uncurry (fun t x => w t * e (pt t) x x)) := by
  have hpair : Continuous (fun p : ℝ × X => (pt p.1, (p.2, p.2))) :=
    (hp.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_snd)
  have h₁ : Continuous (fun p : ℝ × X => w p.1) := hw.comp continuous_fst
  exact h₁.mul (he.comp hpair)

open private forward_metric from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat in
/-- The full numerator has the signed earlier-minus-later endpoint correction
and the variation of the fixed earlier lift in the actual moving metric. -/
theorem native_forward_majorant {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardMajorantContract S := by
  intro hS c T hT hKD F V u f hp hv hs ht
  unfold nativeForwardMajorization
  intro g pt μ K w G W
  let q := S.family.metric c
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let e := scalarMetricFamilyEnergy q g hb
  let L := Real.sqrt (F.metricConstant ^ Module.finrank ℝ E) * F.metricConstant
  let X := TensorH1Compl q 0 0
  let A := fun r (z : X) => w r * e (pt r) z z
  have hk : 0 ≤ K := zero_le_one.trans F.curvatureConstant_ge_one
  have hC : 0 ≤ F.metricConstant := zero_le_one.trans F.metricConstant_ge_one
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hC
  have hw : Continuous w := by unfold w; fun_prop
  obtain ⟨hg, hsub, _⟩ := forward_metric S hS hKD
  have hc : Continuous (Function.uncurry A) := by
    have hpt : Continuous pt := continuous_projIcc
    exact joint_weight hw hpt (fun t (x y : X) => e t x y)
      (scalarMetricFamilyForms_continuous q (g := g) hg hsub hb).2
  have hl (z : X) (t : ℝ) (htt : t ∈ Icc 0 T) (r : ℝ) (hr : r ∈ Icc 0 T) :
      |A r z - A t z| ≤ 4 * K * L * ‖z‖ ^ 2 * |r - t| := by
    rw [mul_assoc (4 * K) L]
    refine weighted_lipschitz (e := fun s => e (pt s) z z) hk ?_ ?_ t htt r hr
    · intro s _
      have hn := scalarMetricFamilyForms_norm q g hb (pt s) z
      exact ⟨hn.2.1, (le_add_of_nonneg_left hn.1).trans hn.2.2.2.1⟩
    · intro s hh
      exact ⟨_, (hv z s hh).2.2⟩
  have hG : IntegrableOn G (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hp.2.2.2.1
  have he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), A t (V t) = w t * G t := by
    filter_upwards [hp.2.1] with t ht'
    obtain ⟨_, _, _, he⟩ := ht'
    exact congrArg (w t * ·) he.symm
  let d := fun t => w t * (W t - K * G t)
  have hd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt (fun r => A r (V t)) (d t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hp.2.1] with t htt ht'
    obtain ⟨htc, heq, _, hG'⟩ := ht'
    have hder : HasDerivAt (fun r => e (pt r) (V t) (V t)) (W t) t := by
      have hi := (hv (V t) t htc).2.2.1.hasDerivAt (Icc_mem_nhds htt.1 htt.2)
      convert hi using 1
      symm
      apply integral_congr_ae
      filter_upwards [heq] with x hx
      rw [hx]
      rfl
    have hwt : HasDerivAt w (w t * -K) t := by
      simpa only [w, mul_one] using ((hasDerivAt_id' t).const_mul (-K)).exp
    have hgt : G t = e (pt t) (V t) (V t) := hG'
    convert hwt.mul hder using 1
    dsimp only [d]
    rw [hgt]
    ring
  let Q := fun h t => w (t + h) *
    (∫ x, (u (pt (t + h)) x - u (pt t) x) ^ 2 ∂μ (t + h)) / h ^ 2
  have hq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ h ∈ Ioo 0 (T - t),
      Q h t ≤ (∫ r in t..t + h, (A r (V t) - A r (V r))) / h ^ 2 := by
    filter_upwards [hs] with t hts h hh
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    have hx := hts (t + h) ⟨le_add_of_nonneg_right hh.1.le, by linarith [hh.2]⟩
    simp only [mul_sub] at hx
    exact hx
  obtain ⟨hi, hu⟩ := combine_upper hc hl (by positivity) (Lp.memLp V) d hd
    (fun t => w t * G t) (IntegrableOn.continuousOn_mul hw.continuousOn hG isCompact_Icc)
    he ht Q hq
  exact ⟨recover_rate (K := K) (W := W) hi hG, hu⟩

end DifferentialGeometry.PDE.RicciFlow
end
