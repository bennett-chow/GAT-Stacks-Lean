/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSobolevVariation

/-! # Physical energy comparison with a later heat slice -/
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

/-- At almost every earlier clock a one may fix its Sobolev lift and test
on the entire following interval. The physical square uses the later volume. -/
def nativeForwardSliceEstimate {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  let e := scalarMetricFamilyEnergy q g hb
  let w := fun t : ℝ => Real.exp (-F.curvatureConstant * t)
  let G := fun t => e (pt t) (V t) (V t)
  ∀ᵐ a ∂volume.restrict (Ioo 0 T), ∀ b ∈ Icc a T,
    w b * (∫ x, (u (pt b) x - u (pt a) x) ^ 2 ∂μ b) ≤
      ∫ r in a..b, w r * (e (pt r) (V a) (V a) - G r)

/-- No higher time regularity of the weak trajectory is required. -/
def nativeForwardSliceComparisonContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u),
      nativeForwardHeatPath S hT F V u → nativeForwardSliceEstimate S hT F V u

variable {T : ℝ}

private lemma from_integral (hT : 0 < T) (Y R : ℝ → ℝ)
    (hi : Integrable R (timeMeasure T))
    (he : ∀ r ∈ Icc (0 : ℝ) T, Y r - Y 0 = ∫ s in (0 : ℝ)..r, R s) :
    AbsolutelyContinuousOnInterval Y 0 T ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt Y (R t) t := by
  have ht : IntervalIntegrable R volume 0 T := by
    rw [intervalIntegrable_iff', uIcc_of_le hT.le]
    exact hi
  have h0 : (0 : ℝ) ∈ uIcc 0 T := by simp
  have hg : EqOn (fun t => Y 0 + ∫ r in (0 : ℝ)..t, R r) Y (Icc (0 : ℝ) T) := by
    intro r hr
    dsimp only
    rw [← he r hr]
    ring
  refine ⟨?_, ?_⟩
  · apply (((LipschitzWith.const (Y 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (ht.absolutelyContinuousOnInterval_intervalIntegral h0)).congr
    rwa [uIcc_of_le hT.le]
  rw [timeMeasure, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ht.ae_hasDerivAt_integral] with t hd ht'
  have hmem : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
  exact ((hd (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht') 0 h0).const_add
    (Y 0)).congr_of_eventuallyEq (by
      filter_upwards [hmem] with r hr using (hg hr).symm)

private lemma tested_mass {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hT : 0 < T) (p : timeH1 (X →L[ℝ] ℝ) T) (z : X) :
    AbsolutelyContinuousOnInterval (fun t => p.toFun t z) 0 T ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt (fun r => p.toFun r z) (p.deriv t z) t := by
  apply from_integral hT _ (fun r => p.deriv r z)
  · exact (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp
      (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.integrableOn p.deriv)
  intro r hr
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  rw [← sub_apply, p.toFun_sub_toFun h0 hr,
    ContinuousLinearMap.intervalIntegral_apply (p.intervalIntegrable_deriv h0 hr)]

private lemma fixed_mass (hT : 0 < T) (J R : ℝ → ℝ)
    (hc : Continuous R)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt J (R t) (Icc 0 T) t) :
    AbsolutelyContinuousOnInterval J 0 T ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt J (R t) t := by
  apply from_integral hT J R hc.integrableOn_Icc
  intro r hr
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 ?_ ?_
    (hc.intervalIntegrable _ _)).symm
  · intro t ht
    exact (hd t ⟨ht.1, ht.2.trans hr.2⟩).continuousWithinAt.mono (Icc_subset_Icc le_rfl hr.2)
  · intro t ht
    have hl := ht.2.trans_le hr.2
    exact (hd t ⟨ht.1.le, hl.le⟩).hasDerivAt (Icc_mem_nhds ht.1 hl)

private lemma weighted_step {K : ℝ} (hT : 0 < T) (D Q : ℝ → ℝ)
    (hc : AbsolutelyContinuousOnInterval D 0 T)
    (hi : Integrable Q (timeMeasure T))
    (hr : ∀ᵐ t ∂timeMeasure T, ∃ d : ℝ, HasDerivAt D d t ∧ d - K * D t ≤ Q t)
    {a : ℝ} (ha : a ∈ Icc 0 T) (hz : D a = 0) (b : ℝ) (hb : b ∈ Icc a T) :
    Real.exp (-K * b) * D b ≤ ∫ r in a..b, Real.exp (-K * r) * Q r := by
  let w := fun r => Real.exp (-K * r)
  have hw : ContDiff ℝ 1 w := by dsimp only [w]; fun_prop
  have hw' (t : ℝ) : HasDerivAt w (w t * -K) t := by
    simpa only [w, mul_one] using ((hasDerivAt_id' t).const_mul (-K)).exp
  let f := fun r => w r * Q r
  have hf : IntegrableOn f (Icc 0 T) :=
    IntegrableOn.continuousOn_mul hw.continuous.continuousOn hi isCompact_Icc
  let A := fun t => ∫ r in a..t, f r
  have hind (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : IntervalIntegrable f volume a t :=
    (intervalIntegrable_iff').mpr
      (hf.mono_set (uIcc_subset_Icc ha ht))
  obtain ⟨ha₁, ha₂⟩ := from_integral hT A f hf (by
    intro t ht
    exact intervalIntegral.integral_interval_sub_left (hind t ht) (hind 0 ⟨le_rfl, hT.le⟩))
  let P := fun t => A t - w t * D t
  have hp : AbsolutelyContinuousOnInterval P 0 T :=
    ha₁.sub (hw.contDiffOn.absolutelyContinuousOnInterval.fun_mul hc)
  have hpos : ∀ᵐ t ∂timeMeasure T, 0 ≤ deriv P t := by
    filter_upwards [hr, ha₂] with t ht ht'
    obtain ⟨d, hd, h⟩ := ht
    change 0 ≤ deriv (A - w * D) t
    rw [(ht'.sub ((hw' t).mul hd)).deriv]
    change 0 ≤ w t * Q t - (w t * -K * D t + w t * d)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ w t from (Real.exp_pos _).le)]
  have hs : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
  have hl := intervalIntegral.integral_nonneg_of_ae_restrict hb.1
    (ae_mono (Measure.restrict_mono hs le_rfl) hpos)
  have hs' : uIcc a b ⊆ uIcc 0 T := by rwa [uIcc_of_le hb.1, uIcc_of_le hT.le]
  rw [(hp.mono hs').integral_deriv_eq_sub] at hl
  have he : P a = 0 := by simp [P, A, hz]
  rw [he, sub_zero] at hl
  exact sub_nonneg.mp hl

private lemma integrated_comparison
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (hT : 0 < T) (K : ℝ) (i : X →L[ℝ] L)
    (J R : ℝ → L →L[ℝ] L →L[ℝ] ℝ) (e : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hs : ∀ t x y, J t x y = J t y x) (hs' : ∀ t x y, R t x y = R t y x)
    (hp : ∀ t x, R t x x ≤ K * J t x x)
    (he : ∀ t x y, e t x y = e t y x) (hn : ∀ t x, 0 ≤ e t x x)
    (hr : ∀ z, Continuous (fun t => R t z z))
    (hj : ∀ z t, t ∈ Icc 0 T → HasDerivWithinAt (fun r => J r z z) (R t z z) (Icc 0 T) t)
    (hE : ∀ z, ContinuousOn (fun t => e t z z) (Icc 0 T))
    (u : ℝ → L) (V : ℝ → X) (p : timeH1 (X →L[ℝ] ℝ) T)
    (Y G U : ℝ → ℝ)
    (hy : ∀ t, Y t = J t (u t) (u t)) (hg : ∀ t, G t = e t (V t) (V t))
    (hu : ∀ t, U t = -R t (u t) (u t))
    (hgi : Integrable G (timeMeasure T)) (hui : Integrable U (timeMeasure T))
    (hY : ∀ t ∈ Icc 0 T, Y 0 - Y t = ∫ r in (0 : ℝ)..t, 2 * G r + U r)
    (hP : ∀ t ∈ Icc 0 T, ∀ z, p.toFun t z = J t (u t) (i z))
    (hd : ∀ᵐ t ∂timeMeasure T, ∀ z, p.deriv t z = -e t (V t) z + R t (u t) (i z))
    (z : X) {a : ℝ} (ha : a ∈ Icc 0 T) (hz : u a = i z) (b : ℝ) (hb : b ∈ Icc a T) :
    Real.exp (-K * b) * J b (u b - u a) (u b - u a) ≤
      ∫ r in a..b, Real.exp (-K * r) * (e r z z - G r) := by
  let D := fun t => Y t - 2 * p.toFun t z + J t (i z) (i z)
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) : D t = J t (u t - i z) (u t - i z) := by
    simp only [D, hy, hP t ht, map_sub, sub_apply, hs t (i z) (u t)]
    ring
  obtain ⟨h₁, d₁⟩ := from_integral hT Y (fun t => -(2 * G t + U t))
    (((hgi.const_mul 2).add hui).neg) (by
      intro t ht
      rw [intervalIntegral.integral_neg, ← hY t ht, neg_sub])
  obtain ⟨h₂, d₂⟩ := tested_mass hT p z
  obtain ⟨h₃, d₃⟩ := fixed_mass hT _ _ (hr (i z)) (hj (i z))
  have hc : AbsolutelyContinuousOnInterval D 0 T := (h₁.sub (h₂.const_mul 2)).add h₃
  rw [hz, ← hD b ⟨ha.1.trans hb.1, hb.2⟩]
  refine weighted_step (K := K) hT D (fun t => e t z z - G t) hc
    ((hE z).integrableOn_Icc.sub hgi) ?_ ha ?_ b hb
  · filter_upwards [ae_restrict_mem measurableSet_Icc, d₁, d₂, d₃, hd] with t ht dy dp dj h
    refine ⟨_, (dy.sub (dp.const_mul 2)).add dj, ?_⟩
    rw [h z, hu, hg, hD t ht]
    have hm := hp t (u t - i z)
    have hq := hn t (V t - z)
    simp only [map_sub, sub_apply, hs' t (i z) (u t), he t z (V t)] at hm hq ⊢
    linarith only [hm, hq]
  · rw [hD a ha, hz, sub_self]
    simp

omit [I.Boundaryless] in
private lemma curvature_control (g : SmoothRiemannianMetric I M) (v : M → ℝ)
    (hi : Integrable (fun x => v x * v x) (riemannianVolumeMeasure I M g))
    (K : ℝ) (h : ∀ x, |metricScalarAt g x| ≤ K) :
    let μ := riemannianVolumeMeasure I M g
    (-(∫ x, metricScalarAt g x * (v x * v x) ∂μ)) ≤ K * (∫ x, v x * v x ∂μ) := by
  intro μ
  have hr := hi.bdd_mul (c := K) (metricScalar_smooth g).continuous.aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact h x))
  rw [← integral_neg, ← integral_const_mul]
  refine integral_mono hr.neg (hi.const_mul K) ?_
  intro x
  dsimp only [Pi.neg_apply]
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (h x)) (mul_self_nonneg _)

open private chronological_variation from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardDissipation in
private lemma earlier_step {D : RealTimeInterval}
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
  let J := scalarL2MetricFamilyMass q g hb
  ∀ a ∈ Icc 0 T, u (pt a) = scalarH1ToL2 q (V a) → ∀ b ∈ Icc a T,
    let z := u (pt b) - u (pt a)
    Real.exp (-F.curvatureConstant * b) * J (pt b) z z ≤
      ∫ r in a..b, Real.exp (-F.curvatureConstant * r) * (e (pt r) (V a) (V a) - G r) := by
  intro q g hb pt e G J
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
  exact fun a ha h₀ b hb' => hstep (V a) ha h₀ b hb'

open private volume_ac from RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
/-- Freeze the earlier Sobolev value, then compare at every later clock.
The nonnegative energy of the difference is discarded only in forward time. -/
theorem native_forward_slice_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardSliceComparisonContract S := by
  intro hS c T hT hKD F V u h
  unfold nativeForwardSliceEstimate
  intro q g hb pt μ e w G
  let y := fun r => u (pt r)
  have hv := h.2.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv] with a ha hv' b hb'
  have hst := earlier_step S hS hT hKD F V u h a (Ioo_subset_Icc_self ha) hv' b hb'
  have hbt : b ∈ Icc (0 : ℝ) T := ⟨ha.1.le.trans hb'.1, hb'.2⟩
  have hsub := (volume_ac q (g (pt b)) (hb _ (pt b).property)).ae_eq (Lp.coeFn_sub (y b) (y a))
  have hvol : μ (pt b) = μ b := by simp only [pt, projIcc_of_mem hT.le hbt]
  let z := y b - y a
  refine le_trans (le_of_eq (congrArg (w b * ·) ?_)) hst
  change (∫ x, (y b x - y a x) ^ 2 ∂μ b) = scalarL2MetricFamilyMass q g hb (pt b) z z
  rw [← hvol, (scalarL2MetricFamilyMass_pair q g hb (pt b) z z).2]
  apply integral_congr_ae
  filter_upwards [hsub] with x hx
  dsimp only [z]
  rw [hx, sq]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
