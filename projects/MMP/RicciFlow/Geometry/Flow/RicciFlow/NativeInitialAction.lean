/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardAveraging
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedPairing

/-! # Laplacian action up to the initial Sobolev trace -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The unweighted action extends to the initial time when that trace
has a minimal Sobolev lift. An integrable majorant of W minus Z gives
a quantitative bound with the exact initial form as its first term. -/
def nativeInitialAction {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (f : ℝ → M → ℝ) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let ν := volume.restrict (Ioo 0 T)
  let e := scalarMetricFamilyEnergy q g hb
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let W := fun t => ∫ x, (2 * ricciTensor (g t) x (gradFun (g t) (f t) x)
    (gradFun (g t) (f t) x) - metricScalarAt (g t) x * normGradSqFun (g t) (f t) x) ∂μ t
  let Z := fun t => ∫ x, (laplacian (LeviCivita (g t)) (g t) (f t) x) ^ 2 ∂μ t
  ∀ z : TensorH1Compl q 0 0, u t₀ = scalarH1ToL2 q z →
    Integrable Z ν ∧ ∀ C : ℝ → ℝ, Integrable C ν →
      (∀ᵐ t ∂ν, 0 ≤ C t ∧ W t ≤ Z t + C t) →
        (∫ t, Z t ∂ν) ≤ e t₀ z z + ∫ t, C t ∂ν

/-- The physical evolution and its existing interior estimates suffice.
No initial continuity of the gradient or higher time trace is assumed. -/
def nativeInitialActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u f),
      nativeForwardHeatPath S hT F V u → nativeForwardPhysicalBalance S hT F V u f →
      nativeForwardInteriorEstimate S hT (c := c) f → nativeInitialAction S hT F u f

open DifferentialGeometry.Analysis
open private good_clock from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardAveraging

private lemma initial_selection {T : ℝ} (hT : 0 < T) (K : ℝ) (E G : ℝ → ℝ)
    (hc : ContinuousOn E (Icc 0 T)) (hg : IntegrableOn G (Icc 0 T))
    (he : ∀ b ∈ Icc 0 T, 0 ≤ ∫ t in (0 : ℝ)..b, Real.exp (-K * t) * (E t - G t))
    (U : Set ℝ) (hu : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ U)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ t ∈ Ioo 0 a, t ∈ U ∧ G t ≤ E 0 + δ := by
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), E t < E 0 + δ := by
    have hl := (hc 0 ⟨le_rfl, hT.le⟩).tendsto.eventually
      (gt_mem_nhds (lt_add_of_pos_right (E 0) hδ))
    exact hl.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlt.and (Ioo_mem_nhdsGT (lt_min hT ha)))
  have hb' : 0 < b := hb
  have hbm := lt_min_iff.mp (hsub (right_mem_Ioc.mpr hb')).2.2
  let F := fun t => Real.exp (-K * t) * (E t - G t)
  have hi : IntegrableOn F (Ioo 0 b) := by
    have hw : Continuous (fun t => Real.exp (-K * t)) := by fun_prop
    exact (IntegrableOn.continuousOn_mul hw.continuousOn (hc.integrableOn_Icc.sub hg)
      isCompact_Icc).mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hbm.1.le))
  have hint : 0 ≤ ∫ t in Ioo 0 b, F t := by
    have hi' := he b ⟨hb'.le, hbm.1.le⟩
    rwa [intervalIntegral.integral_of_le hb'.le, integral_Ioc_eq_integral_Ioo] at hi'
  by_contra hno
  have hneg : ∀ᵐ t ∂volume.restrict (Ioo 0 b), F t < 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hbm.1.le) hu] with t ht htu
    have hgt : E 0 + δ < G t :=
      lt_of_not_ge fun h => hno ⟨t, ⟨ht.1, ht.2.trans hbm.2⟩, htu, h⟩
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (sub_neg.mpr ((hsub (Ioo_subset_Ioc_self ht)).1.trans hgt))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 b)] (-F) :=
    hneg.mono fun _ ht => neg_nonneg.mpr ht.le
  have hz : (∫ t in Ioo 0 b, (-F) t) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    simpa only [Pi.neg_apply, integral_neg, neg_nonpos] using hint
  have haez := (integral_eq_zero_iff_of_nonneg_ae hnn hi.neg).mp hz
  have hμ : volume (Ioo (0 : ℝ) b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb')).ne'
  obtain ⟨t, _, ht, heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ (hneg.and haez)
  exact (neg_pos.mpr ht).ne' heq

private lemma initial_exhaust {T B : ℝ} (hT : 0 < T) (z : ℝ → ℝ) (hn : ∀ t, 0 ≤ z t)
    (hi : ∀ a b : ℝ, 0 < a → a < b → b < T →
      IntegrableOn z (Icc a b) ∧ (∫ t in Icc a b, z t) ≤ B) :
    IntegrableOn z (Ioo 0 T) ∧ (∫ t in Ioo 0 T, z t) ≤ B := by
  obtain ⟨r, _, hr, hl⟩ := exists_seq_strictAnti_tendsto' (half_pos hT)
  let ν := volume.restrict (Ioo 0 T)
  have hcover : AECover ν atTop (fun n => Icc (r n) (T - r n)) := by
    have hu : Tendsto (fun n => T - r n) atTop (𝓝 T) := by simpa using hl.const_sub T
    exact aecover_Ioo_of_Icc hl hu
  have h (n : ℕ) : IntegrableOn z (Icc (r n) (T - r n)) ν ∧
      (∫ t in Icc (r n) (T - r n), z t ∂ν) ≤ B := by
    have hu := sub_lt_self T (hr n).1
    have hsub : Icc (r n) (T - r n) ⊆ Ioo 0 T :=
      fun _ ht => ⟨(hr n).1.trans_le ht.1, ht.2.trans_lt hu⟩
    unfold IntegrableOn ν
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub]
    exact hi _ _ (hr n).1 (by linarith [(hr n).2]) hu
  have hbound := Eventually.of_forall (f := atTop) (fun n => (h n).2)
  have hi' := hcover.integrable_of_integral_bounded_of_nonneg_ae B (fun n => (h n).1)
    (ae_of_all _ hn) hbound
  exact ⟨hi', le_of_tendsto (hcover.integral_tendsto_of_countably_generated hi') hbound⟩

private lemma initial_cost {T : ℝ} (hT : 0 < T) {U : Set ℝ} (hU : U ⊆ Ioo (0 : ℝ) T)
    (hu : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ U)
    (G z W C : ℝ → ℝ) (A : ℝ) (hn : ∀ t, 0 ≤ G t) (hz : ∀ t, 0 ≤ z t)
    (hw : IntegrableOn W (Icc 0 T)) (hc : IntegrableOn C (Ioo 0 T))
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t ∧ W t ≤ z t + C t)
    (hstart : ∀ a δ : ℝ, 0 < a → 0 < δ → ∃ r ∈ Ioo 0 a, r ∈ U ∧ G r ≤ A + δ)
    (h : ∀ r ∈ U, ∀ s ∈ U, r < s → IntegrableOn z (Icc r s) ∧
      G s + (∫ t in r..s, (2 * z t - W t)) ≤ G r) :
    IntegrableOn z (Ioo 0 T) ∧ (∫ t in Ioo 0 T, z t) ≤ A + ∫ t in Ioo 0 T, C t := by
  refine initial_exhaust hT z hz ?_
  intro a b ha hab hb
  obtain ⟨s, hs, hs'⟩ := good_clock hu (ha.trans hab).le hb le_rfl
  obtain ⟨r, hr, hr', _⟩ := hstart a 1 ha zero_lt_one
  refine ⟨(h r hr' s hs' (hr.2.trans (hab.trans hs.1))).1.mono_set
    (Icc_subset_Icc hr.2.le hs.1.le), ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨t, ht, ht', hgt⟩ := hstart a δ ha hδ
  have hts := ht.2.trans (hab.trans hs.1)
  obtain ⟨hi, h₁⟩ := h t ht' s hs' hts
  have hsub : Icc t s ⊆ Ioo (0 : ℝ) T :=
    fun _ hy => ⟨(hU ht').1.trans_le hy.1, hy.2.trans_lt hs.2⟩
  have hj := hw.mono_set (hsub.trans Ioo_subset_Icc_self)
  have hk := hc.mono_set hsub
  have h₂ : (∫ y in Icc t s, z y - C y) ≤ ∫ y in Icc t s, (2 * z y - W y) := by
    refine integral_mono_ae (hi.sub hk) ((hi.const_mul 2).sub hj) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he] with y hy
    change z y - C y ≤ 2 * z y - W y
    linarith only [hy.2]
  rw [integral_sub hi hk] at h₂
  rw [intervalIntegral.integral_of_le hts.le, restrict_Ioc_eq_restrict_Icc] at h₁
  have h₃ := setIntegral_mono_set hi (ae_of_all _ hz)
    (Eventually.of_forall (Icc_subset_Icc ht.2.le hs.1.le))
  have h₄ := setIntegral_mono_set hc (he.mono fun _ hy => hy.1)
    (Eventually.of_forall hsub)
  linarith only [h₁, h₂, h₃, h₄, hn s, hgt]

-- Reuse the comparison behind native_forward_slice_comparison with
-- an arbitrary prescribed lift at zero instead of evaluating a time L²
-- representative at an exceptional clock.
open private integrated_comparison curvature_control from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSliceComparison

open private chronological_variation from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardDissipation in
private lemma initial_lift {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (h : nativeForwardHeatPath S hT F V u) :
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let pt := projIcc 0 T hT.le
  let e := scalarMetricFamilyEnergy q g hb
  let G := fun t => e (pt t) (V t) (V t)
  ∀ z : TensorH1Compl q 0 0, u (pt 0) = scalarH1ToL2 q z →
    ∀ A : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo 0 T), t ∈ A) →
      ∀ a δ : ℝ, 0 < a → 0 < δ → ∃ t ∈ Ioo 0 a, t ∈ A ∧ G t ≤ e (pt 0) z z + δ := by
  intro q g hb pt e G z₀ h₀ A hA a δ ha hδ
  let J := scalarL2MetricFamilyMass q g hb
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let i := scalarH1ToL2 q
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M q)
  let y := fun r => u (pt r)
  let Y := fun r => ∫ x, y r x ^ 2 ∂μ (pt r)
  let U := fun r => ∫ x, metricScalarAt (g (pt r)) x * y r x ^ 2 ∂μ (pt r)
  obtain ⟨_, _, hui, hgi, _, hY⟩ := native_forward_dissipation S hS c T hT hKD F V u h
  have he := native_forward_sobolev_variation S hS c T hT hKD F
  obtain ⟨_, hv, p, hp, hd⟩ := h
  obtain ⟨R, _, _, hr, hc, _, _, hj⟩ := chronological_variation S hS hT hKD F
  have hs (r : ℝ) (x z : L) : J (pt r) x z = J (pt r) z x := by
    rw [(scalarL2MetricFamilyMass_pair q g hb _ x z).2,
      (scalarL2MetricFamilyMass_pair q g hb _ z x).2]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hs' (r : ℝ) (x z : L) : R (pt r) x z = R (pt r) z x := by
    rw [hr, hr]
    congr 1
    apply integral_congr_ae
    filter_upwards with m
    rw [mul_comm (x m) (z m)]
  have hpos (r : ℝ) (x : L) :
      R (pt r) x x ≤ F.curvatureConstant * J (pt r) x x := by
    obtain ⟨hi, hj'⟩ := scalarL2MetricFamilyMass_pair q g hb (pt r) x x
    rw [hr, hj']
    exact curvature_control (g (pt r)) x hi _ (F.scalarBound _
      ⟨le_add_of_nonneg_right (pt r).property.1, by linarith [(pt r).property.2]⟩)
  have hct (z : TensorH1Compl q 0 0) : ContinuousOn (fun r => e (pt r) z z) (Icc 0 T) :=
    fun r hrt => (he z r hrt).2.2.1.continuousWithinAt
  have hpt : Continuous pt := continuous_projIcc
  have hstep := integrated_comparison hT F.curvatureConstant i
    (fun t => J (pt t)) (fun t => R (pt t)) (fun t => e (pt t)) hs hs' hpos
    (fun t x z => (scalarMetricFamilyForms_symm q g hb (pt t) x z).2)
    (fun t z => (scalarMetricFamilyForms_norm q g hb (pt t) z).2.1)
    (fun z => hc.comp (hpt.prodMk (continuous_const (y := (z, z)))))
    (fun z t ht => by
      simpa only [pt, projIcc_of_mem hT.le ht] using hj z z t ht)
    hct y V p Y G U
    (fun t => by
      rw [(scalarL2MetricFamilyMass_pair q g hb _ _ _).2]
      simp only [Y, sq, μ])
    (fun _ => rfl)
    (fun t => by
      rw [hr, neg_neg]
      simp only [U, sq, μ]
      rfl)
    hgi hui.integrableOn_Icc (hY 0 ⟨le_rfl, hT.le⟩)
    (fun t ht z => by
      rw [(scalarL2MetricFamilyMass_pair q g hb _ _ _).2]
      exact hp t ht z)
    (by
      filter_upwards [hv, hd] with t hv' hd' z
      rw [hd', hr, show y t = i (V t) from hv']
      simp only [sub_eq_add_neg, mul_assoc, i]
      rfl)
  refine initial_selection hT F.curvatureConstant (fun r => e (pt r) z₀ z₀) G
    (hct z₀) hgi ?_ A hA ha hδ
  intro b hb'
  refine le_trans ?_ (hstep z₀ ⟨le_rfl, hT.le⟩ h₀ b hb')
  refine mul_nonneg (Real.exp_pos _).le ?_
  rw [(scalarL2MetricFamilyMass_pair q g hb _ _ _).2]
  exact integral_nonneg fun x => mul_self_nonneg _

/-- Recover the full unweighted action from the same weak trajectory.
First use the absolute variation on the fixed domain for integrability.
The bound then accepts the sharper ambient curvature cost. -/
theorem native_initial_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeInitialActionContract S := by
  intro hS c T hT hKD F V u f hp hphys hint
  unfold nativeInitialAction
  intro q g hb μ ν e t₀ W Z z h₀
  let G := fun t => ∫ x, normGradSqFun (g t) (f t) x ∂μ t
  have hn (t : ℝ) : 0 ≤ G t := integral_nonneg fun _ => metric_inner_self_nonneg _ _ _
  have hz (t : ℝ) : 0 ≤ Z t := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hw, U, hU, hu, hpair⟩ := hint
  let A := {t | t ∈ U ∧ G t = e (projIcc 0 T hT.le t) (V t) (V t)}
  have hA : ∀ᵐ t ∂ν, t ∈ A := by
    filter_upwards [hu, hphys.2.1] with t ht h
    obtain ⟨_, _, _, he⟩ := h
    exact ⟨ht, he⟩
  have heq : projIcc 0 T hT.le 0 = t₀ := projIcc_of_mem _ ⟨le_rfl, hT.le⟩
  have hstart (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
      ∃ t ∈ Ioo 0 a, t ∈ U ∧ G t ≤ e t₀ z z + δ := by
    obtain ⟨t, ht, ht', hle⟩ := initial_lift S hS hT hKD F V u hp z
      (by rw [heq]; exact h₀) A hA a δ ha hδ
    rw [heq] at hle
    exact ⟨t, ht, ht'.1, ht'.2.trans_le hle⟩
  have bound (C : ℝ → ℝ) (hi : Integrable C ν)
      (hc : ∀ᵐ t ∂ν, 0 ≤ C t ∧ W t ≤ Z t + C t) :=
    initial_cost hT hU hu G Z W C (e t₀ z z) hn hz hw hi hc hstart
      (fun a ha b hb' hab => (hpair a ha b hb' hab).2)
  refine ⟨(bound (fun t => |W t|) (hw.mono_set Ioo_subset_Icc_self).abs ?_).1,
    fun C hi hc => (bound C hi hc).2⟩
  exact ae_of_all _ fun t => ⟨abs_nonneg _, (le_abs_self _).trans
    (le_add_of_nonneg_left (hz t))⟩

end DifferentialGeometry.PDE.RicciFlow
end
