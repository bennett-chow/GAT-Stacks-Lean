/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardMajorant
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedAction

/-! # Weighted Laplacian action for the actual heat path -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis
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

/-- Physical space and time integrability of the Laplacian square on
proper intervals, with both weighted gradient endpoints. -/
def nativeForwardWeightedEstimate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) (f : ℝ → M → ℝ) : Prop :=
  let g := fun t => S.family.metric (c - T + t)
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let K := F.curvatureConstant
  let w := fun t : ℝ => Real.exp (-K * t)
  let G := fun t => ∫ x, normGradSqFun (g t) (f t) x ∂μ t
  let W := fun t => ∫ x, (2 * ricciTensor (g t) x (gradFun (g t) (f t) x)
    (gradFun (g t) (f t) x) - metricScalarAt (g t) x * normGradSqFun (g t) (f t) x) ∂μ t
  let Z := fun t x => (laplacian (LeviCivita (g t)) (g t) (f t) x) ^ 2
  IntegrableOn W (Icc 0 T) ∧
    ∃ A ⊆ Ioo (0 : ℝ) T, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ A) ∧
    ∀ a ∈ A, ∀ b ∈ A, a < b →
      (∀ᵐ t ∂volume.restrict (Icc a b), Integrable (Z t) (μ t)) ∧
      IntegrableOn (fun t => ∫ x, Z t x ∂μ t) (Icc a b) ∧
      (∫ t in a..b, w t * ∫ x, Z t x ∂μ t) ≤
        (w a * G a - w b * G b + ∫ t in a..b, w t * (W t - K * G t)) / 2

/-- The interior heat equation supplies the limit of forward quotients. -/
def nativeForwardWeightedActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (u f),
      nativeForwardRepresentative S hT (c := c) u f →
      nativeForwardMajorization S hT F u f →
      (∀ t ∈ Ioo 0 T, ∀ x : M,
        let g := S.family.metric (c - T + t)
        HasDerivAt (fun r => f r x) (laplacian (LeviCivita g) g (f t) x) t) →
      nativeForwardWeightedEstimate S hT F f

open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

private lemma action_with_limit {X : Type*} [MeasurableSpace X] {a b δ B : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (μ : ℝ → Measure X)
    (F : ℝ → ℝ → X → ℝ) (f : ℝ → X → ℝ) (J : ℝ → ℝ → ℝ)
    (hi : ∀ h ∈ Ioo 0 δ, IntegrableOn (J h) (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), Integrable (F h t) (μ t) ∧
        (∀ᵐ x ∂μ t, 0 ≤ F h t x) ∧ (∫ x, F h t x ∂μ t) ≤ J h t)
    (hb : Tendsto (fun h => ∫ t in a..b, J h t) (𝓝[>] 0) (𝓝 B))
    (hf : ∀ t ∈ Icc a b, ∀ x, Tendsto (fun h => F h t x) (𝓝[>] 0) (𝓝 (f t x))) :
    nativeActionBound (volume.restrict (Icc a b)) μ f B := by
  obtain ⟨r, _, hr, hr₀⟩ := exists_seq_strictAnti_tendsto' hδ
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr₀, Eventually.of_forall fun n => (hr n).1⟩
  let ν := volume.restrict (Icc a b)
  let w := fun n => J (r n)
  have hw (n : ℕ) : Integrable (w n) ν := (hi _ (hr n)).1
  have hn (n : ℕ) : ∀ᵐ t ∂ν, 0 ≤ w n t :=
    (hi _ (hr n)).2.mono fun _ h => (integral_nonneg_of_ae h.2.1).trans h.2.2
  have hu : Tendsto (fun n => ∫ t, w n t ∂ν) atTop (𝓝 B) := by
    simpa only [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc,
      Function.comp_def, w, ν] using hb.comp hr'
  have hp := ge_of_tendsto' hu fun n => integral_nonneg_of_ae (hn n)
  let L := fun t => liminf (fun j => ENNReal.ofReal (w j t)) atTop
  have hm : AEMeasurable L ν :=
    AEMeasurable.liminf fun j => (hw j).1.aemeasurable.ennreal_ofReal
  obtain ⟨hfin, hbound⟩ := time_fatou ν w hw hn hu (fun _ => le_rfl)
  refine ⟨fun t => (L t).toReal, ?_, ?_, ?_⟩
  · refine ⟨hm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
      lintegral_congr_ae (ofReal_toReal_ae_eq hfin)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_toReal hm hfin, ← ENNReal.toReal_ofReal hp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  filter_upwards [ae_restrict_mem measurableSet_Icc, hfin,
    ae_all_iff.mpr (fun n => (hi _ (hr n)).2)] with t ht hl h
  exact mass_limit (μ t) (fun n => F (r n) t) (f t) (fun n => w n t) h
    (ae_of_all _ fun x => (hf t ht x).comp hr') hl

private lemma read_action {X : Type*} [MeasurableSpace X] {a b B : ℝ}
    (hab : a ≤ b) (μ : ℝ → Measure X) (w : ℝ → ℝ) (hw : Continuous w)
    (hp : ∀ t, 0 < w t) (Z : ℝ → X → ℝ)
    (hm : AEStronglyMeasurable (fun t => ∫ x, Z t x ∂μ t) (volume.restrict (Icc a b)))
    (h : nativeActionBound (volume.restrict (Icc a b)) μ (fun t x => w t * Z t x) B) :
    (∀ᵐ t ∂volume.restrict (Icc a b), Integrable (Z t) (μ t)) ∧
    IntegrableOn (fun t => ∫ x, Z t x ∂μ t) (Icc a b) ∧
    (∫ t in a..b, w t * ∫ x, Z t x ∂μ t) ≤ B := by
  obtain ⟨v, hi, hb, hv⟩ := h
  have hg : IntegrableOn (fun t => w t * ∫ x, Z t x ∂μ t) (Icc a b) := by
    apply hi.mono' (hw.aestronglyMeasurable.mul hm)
    filter_upwards [hv] with t ht
    rw [Real.norm_eq_abs, Pi.mul_apply, ← integral_const_mul,
      abs_of_nonneg (integral_nonneg_of_ae ht.2.1)]
    exact ht.2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hv] with t ht
    exact (ht.1.const_mul (w t)⁻¹).congr (ae_of_all _ fun _ =>
      inv_mul_cancel_left₀ (hp t).ne' _)
  · have hc : Continuous (fun t => (w t)⁻¹) := hw.inv₀ fun t => (hp t).ne'
    exact (IntegrableOn.continuousOn_mul hc.continuousOn hg isCompact_Icc).congr
      (ae_of_all _ fun t => inv_mul_cancel_left₀ (hp t).ne' _)
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]
  refine (integral_mono_ae hg hi ?_).trans hb
  filter_upwards [hv] with t ht
  simpa only [integral_const_mul] using ht.2.2

open private volume_ac from RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
omit [I.Boundaryless] in
private lemma physical_difference (q g g' : SmoothRiemannianMetric I M)
    {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) q g' C)
    (u v : Lp ℝ 2 (riemannianVolumeMeasure I M q)) (f j : M → ℝ)
    (hf : f =ᵐ[riemannianVolumeMeasure I M q] u) (hj : j =ᵐ[riemannianVolumeMeasure I M q] v)
    (w h : ℝ) (hw : 0 < w) :
    let μ := riemannianVolumeMeasure I M g
    let F := fun x => w * (riemannianVolumeDensity g g' x * (f x - j x) ^ 2) / h ^ 2
    Integrable F μ ∧ (∀ᵐ x ∂μ, 0 ≤ F x) ∧
    (∫ x, F x ∂μ) =
      w * (∫ x, (u x - v x) ^ 2 ∂riemannianVolumeMeasure I M g') / h ^ 2 := by
  intro μ F
  let ν := riemannianVolumeMeasure I M g'
  have ha := volume_ac q g' hb
  have he : (fun x => (f x - j x) ^ 2) =ᵐ[ν] (fun x => (u x - v x) ^ 2) := by
    filter_upwards [ha.ae_eq hf, ha.ae_eq hj] with x hx hy
    rw [hx, hy]
  have hi : Integrable (fun x => (f x - j x) ^ 2) ν := by
    refine Integrable.congr ?_ he.symm
    let K := (univ : Set ℝ)
    have hm := (scalarL2MetricFamilyMass_pair q (fun _ => g')
      (fun _ (_ : _ ∈ K) => hb) ⟨0, mem_univ _⟩ (u - v) (u - v)).1
    apply hm.congr
    filter_upwards [ha.ae_eq (Lp.coeFn_sub u v)] with x hx
    rw [hx, sq]
    rfl
  have hi' := (integrable_riemannianVolumeMeasure_iff g g' _).mp hi
  refine ⟨(hi'.const_mul w).div_const _, ae_of_all _ fun x => ?_, ?_⟩
  · have hp := riemannianVolumeDensity_pos g g' x
    dsimp only [F]
    positivity
  dsimp only [F, μ]
  rw [integral_div, integral_const_mul, ← integral_congr_ae he,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g g']
  rfl

variable {T c : ℝ} {D : RealTimeInterval}

private lemma scalar_quotient {f w ρ : ℝ → ℝ} {t d : ℝ}
    (hf : HasDerivAt f d t) (hw : Continuous w) (hr : ContinuousAt ρ t) (he : ρ t = 1) :
    Tendsto (fun h => w (t + h) * (ρ (t + h) * (f (t + h) - f t) ^ 2) / h ^ 2)
      (𝓝[>] 0) (𝓝 (w t * d ^ 2)) := by
  have hl : Tendsto (fun h => t + h) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := t)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0)))
  have hs := (hw.continuousAt.tendsto.comp hl).mul
    ((hr.tendsto.comp hl).mul (hf.tendsto_slope_zero_right.pow 2))
  rw [he, one_mul] at hs
  refine hs.congr' (Eventually.of_forall fun h => ?_)
  simp only [Function.comp_apply, smul_eq_mul, div_eq_mul_inv, mul_pow, inv_pow]
  ring

omit [I.Boundaryless] in
private lemma density_limit (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hKD : Icc (c - T) c ⊆ D.regular) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    let g := fun s => S.family.metric (c - T + s)
    ContinuousAt (fun r => riemannianVolumeDensity (g t) (g r) x) t := by
  intro g
  have hr : c - T + t ∈ D.regular :=
    hKD ⟨le_add_of_nonneg_right ht.1.le, by linarith [ht.2]⟩
  exact ((hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS (g t) hr x).comp t
    ((hasDerivAt_id' t).const_add (c - T))).continuousAt

open private moving_mass from RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedAction
open private time_facts from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardClassical in
omit [I.Boundaryless] in
private lemma square_measurable (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hKD : Icc (c - T) c ⊆ D.regular) {a b : ℝ} (hab : Icc a b ⊆ Ioo (0 : ℝ) T)
    (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
      (Ioo 0 T ×ˢ univ))
    (Z : ℝ → M → ℝ)
    (hz : ∀ t ∈ Ioo 0 T, ∀ x, Z t x = (deriv (fun r => f r x) t) ^ 2) :
    AEStronglyMeasurable
      (fun t => ∫ x, Z t x ∂riemannianVolumeMeasure I M (S.family.metric (c - T + t)))
      (volume.restrict (Icc a b)) := by
  let Sf := S.timeShift (c - T)
  have hreg : Icc a b ⊆ (D.timeShift (c - T)).regular := by
    intro t ht
    change t + (c - T) ∈ D.regular
    exact hKD ⟨le_add_of_nonneg_left (hab ht).1.le, by linarith [(hab ht).2]⟩
  have hc : ContinuousOn (fun p : ℝ × M => Z p.1 p.2) (Icc a b ×ˢ univ) := by
    refine (((time_facts (f := f) hf).1.mono (Set.prod_mono hab (Subset.refl univ))).pow
      2).congr ?_
    intro p hp
    exact hz _ (hab hp.1) _
  have hg : Sf.family.metric = fun t => S.family.metric (c - T + t) := by
    funext t
    exact congrArg S.family.metric (add_comm t (c - T))
  have hm := moving_mass Sf (isSolutionOn_timeShift hS (c - T)) Z hreg hc
  rw [hg] at hm
  exact hm

/-- On the smooth representative the Laplacian is the physical limit.
The earlier spatial measure is held fixed only after inserting the density. -/
theorem native_forward_weighted_action (S : SolutionOn (I := I) (M := M) D) :
    nativeForwardWeightedActionContract S := by
  intro hS c T hT hKD F u f hf hj hd
  unfold nativeForwardWeightedEstimate
  intro g μ K w G W Z
  obtain ⟨hi, U, hU, hu, hJ⟩ := hj
  refine ⟨hi, U, hU, hu, ?_⟩
  intro a ha b hb hab
  obtain ⟨J, h₁, h₂⟩ := hJ a ha b hb hab
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) T :=
    fun _ ht => ⟨(hU ha).1.trans_le ht.1, ht.2.trans_lt (hU hb).2⟩
  have hw : Continuous w := by unfold w; fun_prop
  have hm := square_measurable S hS hKD hsub f hf.1 Z (by
    intro t ht x
    exact congrArg (· ^ 2) (hd t ht x).deriv.symm)
  refine read_action hab.le μ w hw (fun _ => Real.exp_pos _) Z hm ?_
  let pt := projIcc 0 T hT.le
  let Q := fun h t x => w (t + h) *
    (riemannianVolumeDensity (g t) (g (t + h)) x * (f (t + h) x - f t x) ^ 2) / h ^ 2
  refine action_with_limit hab.le (sub_pos.mpr (hU hb).2) μ Q (fun t x => w t * Z t x) J
    ?_ h₂ ?_
  · intro h hh
    refine ⟨(h₁ h hh).1, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, (h₁ h hh).2] with t ht hj'
    have hr : t + h ∈ Ioo (0 : ℝ) T :=
      ⟨add_pos (hsub ht).1 hh.1, by linarith [hh.2, ht.2]⟩
    have hreg : c - T + (t + h) ∈ Icc (c - T) c :=
      ⟨le_add_of_nonneg_right hr.1.le, by linarith [hr.2]⟩
    obtain ⟨hq, hn, he⟩ := physical_difference (S.family.metric c) (g t) (g (t + h))
      (F.metricBound _ hreg) (u (pt (t + h))) (u (pt t)) (f (t + h)) (f t)
      (hf.2 _ hr).2.1 (hf.2 _ (hsub ht)).2.1
      (w (t + h)) h (Real.exp_pos _)
    exact ⟨hq, hn, he.trans_le hj'⟩
  intro t ht x
  exact scalar_quotient (ρ := fun r => riemannianVolumeDensity (g t) (g r) x)
    (f := fun s => f s x) (hd t (hsub ht) x) hw
    (density_limit S hS hKD (hsub ht) x) (riemannianVolumeDensity_self (g t) x)

end DifferentialGeometry.PDE.RicciFlow
end
