/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardInteriorAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeTimeAction

/-! # Averaging the earlier gradient energy -/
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

/-- For the original path one can use any integrated curvature cost C
that controls the excess of the variation over the squared Laplacian. -/
def nativeForwardAveragedEstimate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (_hT : 0 < T)
    (f : ℝ → M → ℝ) : Prop :=
  let g := fun t => S.family.metric (c - T + t)
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let ν := volume.restrict (Ioo 0 T)
  let Y := fun t => ∫ x, f t x ^ 2 ∂μ t
  let R := fun t => ∫ x, metricScalarAt (g t) x * f t x ^ 2 ∂μ t
  let G := fun t => ∫ x, normGradSqFun (g t) (f t) x ∂μ t
  let W := fun t => ∫ x, (2 * ricciTensor (g t) x (gradFun (g t) (f t) x)
    (gradFun (g t) (f t) x) - metricScalarAt (g t) x * normGradSqFun (g t) (f t) x) ∂μ t
  let Z := fun t x => (laplacian (LeviCivita (g t)) (g t) (f t) x) ^ 2
  let z := fun t => ∫ x, Z t x ∂μ t
  (∀ᵐ t ∂ν, Integrable (Z t) (μ t)) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < T → IntegrableOn z (Icc a b)) ∧
    ∀ (K N : ℝ), 0 ≤ K → 0 ≤ N → (∀ᵐ t ∂ν, Y t ≤ N ∧ -K * Y t ≤ R t) →
    let A := (1 + K * T) * N / 2
    (∫ t, G t ∂ν) ≤ A ∧
    ∀ C : ℝ → ℝ, Integrable C ν → (∀ᵐ t ∂ν, 0 ≤ C t ∧ W t ≤ z t + C t) →
    ∀ a b : ℝ, 0 < a → a < b → b < T →
      (∫ t in Icc a b, z t) ≤ A / a + ∫ t, C t ∂ν

/-- The first energy identity and the one-sided second estimate suffice. -/
def nativeForwardAveragingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (c T : ℝ) (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT) (V u f),
    nativeForwardPhysicalBalance S hT F V u f →
    nativeForwardInteriorEstimate S hT (c := c) f → nativeForwardAveragedEstimate S hT (c := c) f

variable {T : ℝ} {U : Set ℝ}

private lemma good_clock (hu : ∀ᵐ r ∂volume.restrict (Ioo 0 T), r ∈ U)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) : ∃ t ∈ Ioo a b, t ∈ U := by
  have h : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae h
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) hu)

private lemma interior_all (hT : 0 < T) (hu : ∀ᵐ r ∂volume.restrict (Ioo 0 T), r ∈ U)
    (P : ℝ → Prop) (z : ℝ → ℝ)
    (h : ∀ a ∈ U, ∀ b ∈ U, a < b →
      (∀ᵐ t ∂volume.restrict (Icc a b), P t) ∧ IntegrableOn z (Icc a b)) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) ∧
    ∀ a b : ℝ, 0 < a → a < b → b < T → IntegrableOn z (Icc a b) := by
  have hi (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < T) :
      (∀ᵐ t ∂volume.restrict (Icc a b), P t) ∧ IntegrableOn z (Icc a b) := by
    obtain ⟨r, hr, hr'⟩ := good_clock hu le_rfl ha (hab.trans hb).le
    obtain ⟨s, hs, hs'⟩ := good_clock hu (ha.trans hab).le hb le_rfl
    obtain ⟨h₁, h₂⟩ := h r hr' s hs' (hr.2.trans (hab.trans hs.1))
    have hsub := Icc_subset_Icc hr.2.le hs.1.le
    exact ⟨ae_restrict_of_ae_restrict_of_subset hsub h₁, h₂.mono_set hsub⟩
  refine ⟨?_, fun a b ha hab hb => (hi a b ha hab hb).2⟩
  obtain ⟨r, _, hr, hl⟩ := exists_seq_strictAnti_tendsto' (half_pos hT)
  have hsub : Ioo (0 : ℝ) T ⊆ ⋃ n, Icc (r n) (T - r n) := by
    intro t ht
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds (lt_min ht.1 (sub_pos.mpr ht.2)))).exists
    exact mem_iUnion.mpr ⟨n, (lt_min_iff.mp hn).1.le, by linarith [(lt_min_iff.mp hn).2]⟩
  apply ae_restrict_of_ae_restrict_of_subset hsub
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  exact (hi _ _ (hr n).1 (by linarith [(hr n).2]) (sub_lt_self _ (hr n).1)).1

private lemma first_average (hT : 0 < T) (K N : ℝ) (hk : 0 ≤ K) (hn : 0 ≤ N)
    (Y G R : ℝ → ℝ) (hy : IntegrableOn Y (Ioo 0 T)) (hg : IntegrableOn G (Ioo 0 T))
    (hr : IntegrableOn R (Ioo 0 T)) (hp : ∀ t, 0 ≤ Y t)
    (hb : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Y t ≤ N ∧ -K * Y t ≤ R t)
    (hd : nativeInteriorDissipation 0 T Y (fun t => 2 * G t + R t)) :
    (∫ t in Ioo 0 T, G t) ≤ (1 + K * T) * N / 2 := by
  have h₁ := (native_time_action 0 T Y (fun t => 2 * G t + R t) hT hy
    ((hg.const_mul 2).add hr) (ae_of_all _ hp) hd).2 N hn (hb.mono fun _ h => h.1)
  have h₂ : (∫ _ : ℝ in Ioo 0 T, -K * N) ≤ ∫ t in Ioo 0 T, R t := by
    refine integral_mono_ae (integrable_const _) hr ?_
    filter_upwards [hb] with t ht
    exact (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr hk)).trans ht.2
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul] at h₂
  rw [integral_add (hg.const_mul 2) hr, integral_const_mul] at h₁
  linarith only [h₁, h₂]

private lemma second_average (hU : U ⊆ Ioo (0 : ℝ) T)
    (hu : ∀ᵐ r ∂volume.restrict (Ioo 0 T), r ∈ U)
    (G z W C : ℝ → ℝ) (A : ℝ) (hg : IntegrableOn G (Ioo 0 T))
    (hA : (∫ t in Ioo 0 T, G t) ≤ A) (hn : ∀ t, 0 ≤ G t) (hz : ∀ t, 0 ≤ z t)
    (hw : IntegrableOn W (Icc 0 T)) (hc : IntegrableOn C (Ioo 0 T))
    (he : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ C t ∧ W t ≤ z t + C t)
    (h : ∀ r ∈ U, ∀ s ∈ U, r < s → IntegrableOn z (Icc r s) ∧
      G s + (∫ t in r..s, (2 * z t - W t)) ≤ G r)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < T) :
    (∫ t in Icc a b, z t) ≤ A / a + ∫ t in Ioo 0 T, C t := by
  obtain ⟨s, hs, hs'⟩ := good_clock hu (ha.trans hab).le hb le_rfl
  have ho : Ioo (0 : ℝ) a ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl (hab.trans hb).le
  let D := (∫ t in Icc a b, z t) - ∫ t in Ioo 0 T, C t
  have hd : ∀ᵐ r ∂volume.restrict (Ioo 0 a), D ≤ G r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset ho hu] with r hr hr'
    have hrs := hr.2.trans (hab.trans hs.1)
    obtain ⟨hi, h₁⟩ := h r hr' s hs' hrs
    have hsub : Icc r s ⊆ Ioo (0 : ℝ) T :=
      fun _ ht => ⟨(hU hr').1.trans_le ht.1, ht.2.trans_lt hs.2⟩
    have hj := hw.mono_set (hsub.trans Ioo_subset_Icc_self)
    have hk := hc.mono_set hsub
    have h₂ : (∫ t in Icc r s, z t - C t) ≤
        ∫ t in Icc r s, (2 * z t - W t) := by
      refine integral_mono_ae (hi.sub hk) ((hi.const_mul 2).sub hj) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he] with t ht
      change z t - C t ≤ 2 * z t - W t
      linarith only [ht.2]
    rw [integral_sub hi hk] at h₂
    rw [intervalIntegral.integral_of_le hrs.le, restrict_Ioc_eq_restrict_Icc] at h₁
    have h₃ := setIntegral_mono_set hi (ae_of_all _ hz)
      (Eventually.of_forall (Icc_subset_Icc hr.2.le hs.1.le))
    have h₄ := setIntegral_mono_set hc (he.mono fun _ ht => ht.1)
      (Eventually.of_forall hsub)
    dsimp only [D]
    linarith only [h₁, h₂, h₃, h₄, hn s]
  have h₅ : (∫ _ : ℝ in Ioo 0 a, D) ≤ A :=
    (integral_mono_ae (integrable_const D) (hg.mono_set ho) hd).trans
      ((setIntegral_mono_set hg (ae_of_all _ hn) (Eventually.of_forall ho)).trans hA)
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal ha.le, smul_eq_mul, mul_comm] at h₅
  exact sub_le_iff_le_add.mp ((le_div_iff₀ ha).mpr h₅)

/-- Interior averaging requires only the one-sided energy comparison,
so it remains valid at rough initial data. -/
theorem native_forward_averaging {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardAveragingContract S := by
  intro c T hT F V u f hp he
  unfold nativeForwardAveragedEstimate
  intro g μ ν Y R G W Z z
  obtain ⟨hw, U, hU, hu, hpair⟩ := he
  obtain ⟨_, _, hy, hg, hr, hd⟩ := hp
  obtain ⟨hi, ht⟩ := interior_all hT hu (fun t => Integrable (Z t) (μ t)) z
    (fun a ha b hb hab =>
      ⟨(hpair a ha b hb hab).1, (hpair a ha b hb hab).2.1⟩)
  refine ⟨hi, ht, ?_⟩
  intro K N hk hn hb A
  have hA := first_average hT K N hk hn Y G R hy hg hr
    (fun t => integral_nonneg fun x => sq_nonneg _) hb hd
  refine ⟨hA, ?_⟩
  intro C hc he
  exact second_average hU hu G z W C A hg hA
    (fun t => integral_nonneg fun x => metric_inner_self_nonneg _ _ _)
    (fun t => integral_nonneg fun x => sq_nonneg _) hw hc he
    (fun a ha b hb hab => (hpair a ha b hb hab).2)

end DifferentialGeometry.PDE.RicciFlow
end
