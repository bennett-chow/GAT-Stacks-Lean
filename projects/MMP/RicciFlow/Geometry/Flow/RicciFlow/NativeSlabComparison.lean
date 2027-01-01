/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff

/-! # Global comparison from a finite gradient action -/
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


/-- Nonnegative subsolutions need only an integrable control of their squared gradient. -/
def nativeSlabComparisonContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (a T K : ℝ) (J : Set ℝ), 0 < T → 0 ≤ K → IsOpen J → J ⊆ D.regular →
    (∀ r ∈ Icc 0 T, a + r ∈ J) →
    (∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    ∀ (L : C^∞⟮I, M; ℝ⟯), exceptionalSlabBounds S a T L →
    ∀ (V : ℝ → C^∞⟮I, M; ℝ⟯) (U : ℝ → M → ℝ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)) →
    slabAction S a T U →
    (∀ r ∈ Icc 0 T, ∀ x,
      normGradSqFun (S.family.metric (a + r)) (V (a + r)) x ≤ U (a + r) x) →
    (∀ x, V a x = 0) → (∀ r ∈ Icc 0 T, ∀ x, 0 ≤ V (a + r) x) →
    (∀ r ∈ Icc 0 T, ∀ x, deriv (fun t => V t x) (a + r) ≤
      ΔG (S.family.metric (a + r)) (V (a + r)) x) →
    ∀ x, V (a + T) x = 0

open DifferentialGeometry.Analysis
open private compact_ftc exhaust_slice from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction
open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

private def cutRate (g : SmoothRiemannianMetric I M) (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (χ : C^∞⟮I, M; ℝ⟯) (K t : ℝ) (x : M) : ℝ :=
  χ x * (deriv (fun s => V s x) t - (K + metricScalarAt g x) * V t x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [SigmaCompactSpace M] in
private lemma heat_slice_dt {V : ℝ → C^∞⟮I, M; ℝ⟯} {J : Set ℝ} (ho : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    {t : ℝ} (ht : t ∈ J) (x : M) :
    HasDerivAt (fun z => V z x) (deriv (fun s => V s x) t) t := by
  have h := (hu (t,x) ⟨ht, mem_univ _⟩).contMDiffAt
    ((ho.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have hh : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun z => V z x) t :=
    h.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp)).hasDerivAt

omit [I.Boundaryless] in
private lemma moving_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (q : SmoothRiemannianMetric I M)
    (V : ℝ → C^∞⟮I, M; ℝ⟯) (χ : C^∞⟮I, M; ℝ⟯)
    (K a r : ℝ) (ht : a + r ∈ D.regular) (x : M)
    (hd : HasDerivAt (fun z => V z x) (deriv (fun s => V s x) (a + r)) (a + r)) :
    let g := fun s => S.family.metric (a + s)
    HasDerivAt (fun s => riemannianVolumeDensity q (g s) x *
      (Real.exp (-K * s) * (χ x * V (a + s) x)))
      (riemannianVolumeDensity q (g r) x *
        (Real.exp (-K * r) * cutRate (g r) V χ K (a + r) x)) r := by
  intro g
  have hv := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q ht x
  have he := ((hasDerivAt_id' r).const_mul (-K)).exp
  have ht' := (hasDerivAt_id' r).const_add a
  convert (hv.scomp r ht').mul (he.mul ((hd.scomp r ht').const_mul (χ x))) using 1
  · rfl
  dsimp only [cutRate, g, SolutionOn.scalar, SolutionFamily.scalar, Function.comp_apply]
  simp only [SolutionOn.family_metric, one_smul, Pi.mul_apply]
  ring

omit [I.Boundaryless] in
private lemma weighted_ftc {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    (K : ℝ) {a T : ℝ} (hT : 0 < T) (hreg : ∀ r ∈ Icc 0 T, a + r ∈ J)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hz : ∀ x, V a x = 0) :
    let g := fun r => S.family.metric (a + r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let A := fun r => Real.exp (-K * r) * ∫ x, cutRate (g r) V χ K (a + r) x ∂μ r
    Integrable A (timeMeasure T) ∧ (∫ r, A r ∂timeMeasure T) =
      Real.exp (-K * T) * ∫ x, χ x * V (a + T) x ∂μ T := by
  intro g μ A
  let q := S.family.metric a
  let ν := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let B := {r | a + r ∈ J}
  have hB : IsOpen B := ho.preimage (continuous_const.add continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (a + p.1, p.2)) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  have hm : Set.MapsTo (fun p : ℝ × M => (a + p.1, p.2)) (B ×ˢ (univ : Set M))
      (D.regular ×ˢ (univ : Set M)) := fun p ht => ⟨hj ht.1, mem_univ _⟩
  let F := fun r x => riemannianVolumeDensity q (g r) x *
    (Real.exp (-K * r) * (χ x * V (a + r) x))
  let R := fun r x => riemannianVolumeDensity q (g r) x *
    (Real.exp (-K * r) * cutRate (g r) V χ K (a + r) x)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (B ×ˢ (univ : Set M)) := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
    have hv := (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q).comp hrev.contMDiffOn hm
    have he : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Real.exp (-K * p.1)) :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst)
    have hu' := hu.comp hrev.contMDiffOn (s := B ×ˢ (univ : Set M))
      (fun p h => ⟨h.1, mem_univ _⟩)
    exact hv.mul (he.contMDiffOn.mul
      ((χ.contMDiff.comp contMDiff_snd).contMDiffOn.mul hu'))
  have ht := compact_ftc (μ := ν) hB F R (K := tsupport χ) hs hf
    (fun r x _ hx => by simp [F, image_eq_zero_of_notMem_tsupport hx])
    (fun r x _ hx => by simp [R, cutRate, image_eq_zero_of_notMem_tsupport hx])
    (fun r hr x => moving_rate S hS q V χ K a r (hj hr) x (heat_slice_dt ho hu hr x))
    hT (fun r hr => hreg r hr)
  have he (r : ℝ) : A r = ∫ x, R r x ∂ν := by
    dsimp only [A]
    rw [← integral_const_mul]
    exact integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  rw [funext he]
  refine ⟨ht.1, ht.2.trans ?_⟩
  have he0 : (∫ x, F 0 x ∂ν) = 0 := by simp [F, hz]
  rw [he0, sub_zero, ← integral_const_mul]
  exact (integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g T) _).symm

private lemma rate_bound {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hp : ∀ x, 0 ≤ χ x)
    {t K : ℝ} (ht : t ∈ J) (hk : ∀ x, -K ≤ metricScalarAt (S.family.metric t) x)
    (hv : ∀ x, 0 ≤ V t x)
    (hd : ∀ x, deriv (fun z => V z x) t ≤ ΔG (S.family.metric t) (V t) x)
    (U : M → ℝ) (hb : ∀ x, normGradSqFun (S.family.metric t) (V t) x ≤ U x)
    {l : ℝ} (hl : 0 ≤ l) :
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure I M g
    Integrable U μ → Integrable (normGradSqFun g χ) μ →
      2 * l * (∫ x, cutRate g V χ K t x ∂μ) ≤
        l ^ 2 * (∫ x, normGradSqFun g χ x ∂μ) + ∫ x, U x ∂μ := by
  intro g μ hi he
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
  obtain ⟨h₁, h₂, hg⟩ := compact_scalar_green g (gradG g (V t)) χ hs
  have hr := integral_mono hR h₂ (fun x => mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (neg_le_iff_add_nonneg'.mp (hk x)) (hv x)) |>.trans (hd x))
    (hp x))
  rw [← neg_eq_iff_eq_neg.mpr hg] at hr
  refine (mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * l by positivity)).trans ?_
  rw [mul_neg, ← neg_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (he.const_mul _) hi]
  apply integral_mono (h₁.const_mul _) ((he.const_mul _).add hi)
  intro x
  have h := pointwise_quadratic g x (gradFun g χ x) (gradFun g (V t) x) 1 l one_pos
  rw [g.symm x (gradFun g χ x) (gradFun g (V t) x)] at h
  change -(2 * l) * g.inner x (gradFun g (V t) x) (gradFun g χ x) ≤
    l ^ 2 * normGradSqFun g χ x + U x
  refine le_trans ?_ (add_le_add_right (hb x) _)
  change _ ≤ l ^ 2 * g.inner x (gradFun g χ x) (gradFun g χ x) +
    g.inner x (gradFun g (V t) x) (gradFun g (V t) x)
  linarith only [h]

private lemma vanish_test {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B C : X → ℝ} (ha : Integrable A μ) (hb : Integrable B μ)
    (hc : Integrable C μ) (hp : 0 ≤ ∫ r, A r ∂μ)
    (h : ∀ l : ℝ, 0 ≤ l → ∀ᵐ r ∂μ, 2 * l * A r ≤ l ^ 2 * B r + C r) :
    (∫ r, A r ∂μ) ^ 2 ≤ (∫ r, B r ∂μ) * ∫ r, C r ∂μ := by
  have hq (l : ℝ) : 0 ≤ (∫ r, B r ∂μ) * (l * l) + (-2 * ∫ r, A r ∂μ) * l +
      ∫ r, C r ∂μ := by
    have hh := integral_mono_ae (ha.const_mul (2 * |l|))
      ((hb.const_mul (|l| ^ 2)).add hc) (h |l| (abs_nonneg _))
    simp only [Pi.add_apply, integral_add (hb.const_mul _) hc, integral_const_mul,
      sq_abs] at hh
    linarith only [hh, mul_le_mul_of_nonneg_right (le_abs_self l) hp]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

omit [I.Boundaryless] in
private lemma vanish_limit (g : SmoothRiemannianMetric I M)
    (v : C^∞⟮I, M; ℝ⟯) (hv : ∀ x, 0 ≤ v x)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯) (hs : ∀ j, HasCompactSupport (χ j))
    (hp : ∀ j x, χ j x ∈ Icc 0 1) (ht : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    {B : ℕ → ℝ} {e : ℝ} (he : 0 < e) (hb : Tendsto B atTop (𝓝 0))
    (hc : ∀ j, (e * ∫ x, χ j x * v x ∂riemannianVolumeMeasure I M g) ^ 2 ≤ B j) :
    ∀ x, v x = 0 := by
  let μ := riemannianVolumeMeasure I M g
  let f := fun j => ∫ x, χ j x * v x ∂μ
  have hf (j : ℕ) : 0 ≤ f j := integral_nonneg fun x => mul_nonneg (hp j x).1 (hv x)
  have hl : Tendsto (fun j => (e * f j) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun j => sq_nonneg _) hc
  have h := hl.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, abs_of_nonneg (mul_nonneg he.le (hf _))] at h
  have hh : Tendsto f atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ he.ne', zero_div] using h.div_const e
  have hi (j : ℕ) : Integrable (fun x => χ j x * v x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((χ j).contMDiff.continuous.mul v.contMDiff.continuous) (hs j).mul_right
  obtain ⟨hi', ht'⟩ := exhaust_slice μ v v.contMDiff.continuous.measurable hv
    (fun j => χ j) hp ht hi
    ((ENNReal.tendsto_ofReal hh).liminf_eq.trans_lt ENNReal.ofReal_lt_top)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hv) hi').mp
    (tendsto_nhds_unique ht' hh)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  exact congrFun (Measure.eq_of_ae_eq hae v.contMDiff.continuous continuous_const)

/-- Compare by compact tests and a quadratic estimate before removing their supports. -/
theorem native_slab_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeSlabComparisonContract S := by
  intro hS a T K J hT hk ho hj hreg hl L hL V U hu hi hb hz hv hd
  have hcut := native_exceptional_cutoff S hS a T (fun r h => hj (hreg r h)) L hL
    (fun _ => 0) (fun _ _ => le_rfl) continuousOn_const
    (by simp [slabAction]) 1 le_rfl
  obtain ⟨χ, hs, hp, ht, he, hm⟩ := hcut
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, zero_div, add_zero, Real.log_one,
    one_pow, one_mul] at he hm
  let g := fun r => S.family.metric (a + r)
  let μ := fun r => riemannianVolumeMeasure I M (g r)
  let B := fun j r => ∫ x, normGradSqFun (g r) (χ j) x ∂μ r
  let C := fun r => ∫ x, U (a + r) x ∂μ r
  have hf := hv T ⟨hT.le, le_rfl⟩
  have hlim : Tendsto (fun j => (∫ r, B j r ∂timeMeasure T) *
      ∫ r, C r ∂timeMeasure T) atTop (𝓝 0) := by
    simpa only [zero_mul] using hm.mul_const (∫ r, C r ∂timeMeasure T)
  apply vanish_limit (g T) (V (a + T)) hf χ hs hp ht (Real.exp_pos (-K * T)) hlim
  intro j
  let A := fun r => Real.exp (-K * r) * ∫ x, cutRate (g r) V (χ j) K (a + r) x ∂μ r
  obtain ⟨ha, ha'⟩ := weighted_ftc S hS ho hj V hu K hT hreg (χ j) (hs j) hz
  have hnn : 0 ≤ ∫ r, A r ∂timeMeasure T := ha'.symm ▸
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x => mul_nonneg (hp j x).1 (hf x))
  rw [← ha']
  apply vanish_test ha (he j).2 hi.2 hnn
  intro l h
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)),
    (he j).1, hi.1] with r hr he' hi'
  have h₁ := rate_bound S hS ho hj V hu (χ j) (hs j) (fun x => (hp j x).1)
    (hreg r hr) (hl r hr) (hv r hr) (hd r hr) _ (hb r hr) h hi' he'
  have h₂ : 0 ≤ l ^ 2 * B j r + C r := add_nonneg
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun x => metric_inner_self_nonneg (g r) x _))
    (integral_nonneg fun x => (metric_inner_self_nonneg (g r) x _).trans (hb r hr x))
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left h₂ (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hr.1)))

end DifferentialGeometry.PDE.RicciFlow
end
