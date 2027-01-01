/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Geometry.Flow.RicciFlow.VectorQuotientMassVariation

/-! # Actual completed moving-weight vector mass variation -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩
private local instance completeModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance manifoldOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private local instance manifoldTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

private lemma bilin_difference_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ a b, |B a b| ≤ L * ‖a‖ * ‖b‖) (a b c d : V) :
    |B a b - B c d| ≤ L * ‖a - c‖ * ‖b‖ + L * ‖c‖ * ‖b - d‖ := by
  have he : B a b - B c d = B (a - c) b + B c (b - d) := by simp
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

private lemma continuous_bilin_of_dense {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : P → V →L[ℝ] V →L[ℝ] ℝ)
    {L : ℝ} (hb : ∀ t a b, |B t a b| ≤ L * ‖a‖ * ‖b‖)
    {s : Set V} (hs : Dense s)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Continuous (fun t => B t a b)) :
    Continuous (fun p : P × (V × V) => B p.1 p.2.1 p.2.2) := by
  have hfixed (a b : V) : Continuous (fun t => B t a b) := by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp ((hs.prod hs) (a, b))
    have ha := (continuous_fst.tendsto (a, b)).comp hlim
    have hd := (continuous_snd.tendsto (a, b)).comp hlim
    have herror : Tendsto (fun n => L * ‖(x n).1 - a‖ * ‖(x n).2‖ +
        L * ‖a‖ * ‖(x n).2 - b‖) atTop (𝓝 0) := by
      simpa using ((((tendsto_const_nhds (x := L)).mul
        (ha.sub (tendsto_const_nhds (x := a))).norm).mul hd.norm).add
        ((tendsto_const_nhds (x := L * ‖a‖)).mul
          (hd.sub (tendsto_const_nhds (x := b))).norm))
    have hu : TendstoUniformly (fun n t => B t (x n).1 (x n).2) (fun t => B t a b) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hn t
      rw [Real.dist_eq, abs_sub_comm]
      exact (bilin_difference_bound (B t) (hb t) _ _ _ _).trans_lt hn
    exact hu.continuous (Eventually.of_forall fun n => hc _ (hx n).1 _ (hx n).2).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have herror : Tendsto (fun q : P × (V × V) =>
      L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc' : Continuous (fun q : P × (V × V) =>
        L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖) := by fun_prop
    simpa using hc'.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × (V × V) => B q.1 q.2.1 q.2.2 - B q.1 p.2.1 p.2.2)
      (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun q => norm_nonneg _)
      (fun q => by simpa only [Real.norm_eq_abs] using
        bilin_difference_bound (B q.1) (hb q.1) q.2.1 q.2.2 p.2.1 p.2.2) herror
  have ht := ((hfixed p.2.1 p.2.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht

private lemma continuous_pair_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ r a b, |B r a b| ≤ L * ‖a‖ * ‖b‖)
    (hc : ∀ a b, Continuous (fun r => B r a b)) (s t : ℝ) :
    Continuous (fun p : V × V => ∫ r in s..t, B r p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let A (z : V × V) :=
    L * ‖z.1 - p.1‖ * ‖z.2‖ + L * ‖p.1‖ * ‖z.2 - p.2‖
  have he : Tendsto (fun z => A z * |t - s|) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun z => A z * |t - s|) := by dsimp [A]; fun_prop
    simpa [A] using h.continuousAt.tendsto (x := p)
  have hn (z : V × V) :
      ‖(∫ r in s..t, B r z.1 z.2) - ∫ r in s..t, B r p.1 p.2‖ ≤ A z * |t - s| := by
    rw [← intervalIntegral.integral_sub ((hc _ _).intervalIntegrable _ _)
      ((hc _ _).intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r _
    exact (by simpa only [Real.norm_eq_abs] using
      bilin_difference_bound (B r) (hb r) z.1 z.2 p.1 p.2)
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun z => norm_nonneg _) hn he)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add (tendsto_const_nhds (x := ∫ r in s..t, B r p.1 p.2))

private lemma derivative_of_ftc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {lo hi : ℝ} (hlt : lo < hi)
    (J R : Icc lo hi → Y) (hR : Continuous R)
    (hftc : ∀ (s t : Icc lo hi), J t - J s = ∫ r in (s : ℝ)..(t : ℝ), R (projIcc lo hi hlt.le r))
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    HasDerivWithinAt (fun r => J (projIcc lo hi hlt.le r)) (R ⟨t,ht⟩) (Icc lo hi) t := by
  have hc := hR.comp (continuous_projIcc (h := hlt.le))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable lo t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (J ⟨lo,left_mem_Icc.mpr hlt.le⟩)
  simp only [Function.comp_apply,projIcc_of_mem hlt.le ht] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro r hr
  rw [projIcc_of_mem hlt.le hr]
  have he := hftc ⟨lo,left_mem_Icc.mpr hlt.le⟩ ⟨r,hr⟩
  exact (eq_add_of_sub_eq he).trans (add_comm _ _)

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private lemma forward_weight_variation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (φ θ : ℝ → C^∞⟮I, M; ℝ⟯)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => φ p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hderiv : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun r => φ r x) (θ t x) t)
    (U Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt (fun r => ∫ x, φ r x * (S.family.metric r).inner x (U x) (Z x)
      ∂riemannianVolumeMeasure I M (S.family.metric r))
      (∫ x, θ t x * (S.family.metric t).inner x (U x) (Z x) - φ t x *
        (2 * ricciTensor (S.family.metric t) x (U x) (Z x) +
          metricScalarAt (S.family.metric t) x * (S.family.metric t).inner x (U x) (Z x))
        ∂riemannianVolumeMeasure I M (S.family.metric t)) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => (S.family.metric p.1).inner p.2 (U p.2) (Z p.2))
      (D.regular ×ˢ (univ : Set M)) := by
    intro p hp
    exact ((hS.smoothMetric.pairSmoothAt
      (D.regular_isOpen.mem_nhds hp.1) ![U, Z]).of_le (by simp)).contMDiffWithinAt
  have hh := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    S.family.metric D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn Subset.rfl α i j)
    (fun r x => φ r x * (S.family.metric r).inner x (U x) (Z x)) (hφ.mul hm) hU
    (fun r _ x hx => by
      have hz : U x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hz, ((S.family.metric r).inner x).map_zero₂, mul_zero]) ht
  have hpde (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun r => (S.family.metric r).inner x v w)
        (-2 * ricciTensor (S.family.metric t) x v w) t := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      metricDerivAt S hS ⟨t, ht⟩ x v w
  apply hh.congr_deriv
  apply integral_congr_ae
  filter_upwards [] with x
  have hd := ((hderiv t ht x).mul (hpde x (U x) (Z x))).deriv
  change deriv (fun r => φ r x * (S.family.metric r).inner x (U x) (Z x)) t = _ at hd
  rw [hd, traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.family.metric hpde x]
  ring

end Core

private lemma completed_weight_variation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (hT : 0 < T) (core : Y → X) (hdense : DenseRange core)
    (J R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hbound : ∀ t a b, |J t a b| ≤ L * ‖a‖ * ‖b‖ ∧ |R t a b| ≤ L * ‖a‖ * ‖b‖)
    (hcc : ∀ U Z, Continuous (fun t => R t (core U) (core Z)))
    (hcs : ∀ t U Z, J t (core U) (core Z) = J t (core Z) (core U))
    (hcoreftc : ∀ U Z (s t : Icc (0 : ℝ) T),
      J t (core U) (core Z) - J s (core U) (core Z) =
        ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) (core U) (core Z)) :
    let pt := projIcc 0 T hT.le
    Continuous J ∧ Continuous (fun p : Icc (0 : ℝ) T × (X × X) => R p.1 p.2.1 p.2.2) ∧
    (∀ t a b, J t a b = J t b a) ∧
    (∀ (a b : X) (s t : Icc (0 : ℝ) T),
      J t a b - J s a b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) a b) ∧
    (∀ (a b : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (pt r) a b) (R ⟨t, ht⟩ a b) (Icc 0 T) t) ∧
    (∀ t, ‖J t‖ ≤ L ∧ ‖R t‖ ≤ L) ∧
    ∀ (s t : Icc (0 : ℝ) T), ‖J t - J s‖ ≤ L * |(t : ℝ) - (s : ℝ)| := by
  intro pt
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hRc : Continuous (fun p : Icc (0 : ℝ) T × (X × X) => R p.1 p.2.1 p.2.2) := by
    apply continuous_bilin_of_dense R (fun t a b => (hbound t a b).2) hdense
    rintro a ⟨U, rfl⟩ b ⟨Z, rfl⟩
    exact hcc U Z
  have hpt : Continuous pt := continuous_projIcc (h := hT.le)
  have hpair (a b : X) : Continuous (fun r => R (pt r) a b) :=
    hRc.comp (hpt.prodMk (continuous_const (y := (a, b))))
  have hftc (a b : X) (s t : Icc (0 : ℝ) T) :
      J t a b - J s a b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) a b := by
    have hi := continuous_pair_integral (fun r => R (pt r))
      (fun r a b => (hbound (pt r) a b).2) hpair (s : ℝ) (t : ℝ)
    have hclosed : IsClosed {p : X × X |
        J t p.1 p.2 - J s p.1 p.2 = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) p.1 p.2} :=
      isClosed_eq (by fun_prop) hi
    refine (hdense.prod hdense).induction
      (P := fun p => J t p.1 p.2 - J s p.1 p.2 =
        ∫ r in (s : ℝ)..(t : ℝ), R (pt r) p.1 p.2) ?_ hclosed (a, b)
    rintro ⟨a, b⟩ ⟨⟨U, rfl⟩, ⟨Z, rfl⟩⟩
    exact hcoreftc U Z s t
  have hLip (s t : Icc (0 : ℝ) T) : ‖J t - J s‖ ≤ L * |(t : ℝ) - (s : ℝ)| := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg hL0 (abs_nonneg _))
    intro a b
    change ‖J t a b - J s a b‖ ≤ _
    rw [hftc]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r => R (pt r) a b) (C := L * ‖a‖ * ‖b‖)
      (a := (s : ℝ)) (b := (t : ℝ))
      (fun r _ => by simpa only [Real.norm_eq_abs] using (hbound (pt r) a b).2)
    convert hh using 1
    ring
  have hJL : LipschitzWith ⟨L, hL0⟩ J := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
      NNReal.coe_mk] using! hLip t s
  refine ⟨hJL.continuous, hRc, ?_, hftc, ?_, ?_, hLip⟩
  · intro t a b
    have hc : IsClosed {p : X × X |
        J t p.1 p.2 = J t p.2 p.1} := isClosed_eq (by fun_prop) (by fun_prop)
    refine (hdense.prod hdense).induction
      (P := fun p => J t p.1 p.2 = J t p.2 p.1) ?_ hc (a, b)
    rintro ⟨a, b⟩ ⟨⟨U, rfl⟩, ⟨Z, rfl⟩⟩
    exact hcs t U Z
  · intro a b t ht
    have hrc : Continuous (fun t => R t a b) :=
      hRc.comp (continuous_id.prodMk (continuous_const (y := (a, b))))
    exact derivative_of_ftc hT (fun t => J t a b) (fun t => R t a b) hrc (hftc a b) t ht
  · intro t
    constructor
    · apply ContinuousLinearMap.opNorm_le_bound₂ _ hL0
      intro a b
      simpa only [Real.norm_eq_abs] using (hbound t a b).1
    · apply ContinuousLinearMap.opNorm_le_bound₂ _ hL0
      intro a b
      simpa only [Real.norm_eq_abs] using (hbound t a b).2


private lemma weighted_mass_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (φ θ : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T C KR KS A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (ha : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (c - t) x| ≤ A)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |θ (c - t) x| ≤ B) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let W := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (φ (c - t)) (φ (c - t)).contMDiff A hA (ha t t.property)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (θ (c - t)) (θ (c - t)).contMDiff B hB (hd t t.property)
    let J := fun t => (J₀ t).comp (W t)
    let R := fun t => (R₀ t).comp (W t) - (J₀ t).comp (V t)
    (∀ (U Z : compactlySupportedSmoothTangentSections (I := I) (M := M))
        (t : Icc (0 : ℝ) T),
      let a := (compactTangentTensorEquiv q U : TensorL2 1 0 q)
      let b := (compactTangentTensorEquiv q Z : TensorL2 1 0 q)
      let μ := riemannianVolumeMeasure I M (g t)
      Integrable (fun x => φ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      Integrable (fun x => φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      J t a b = ∫ x, φ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ ∧
      R t a b = ∫ x, φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ) := by
  intro q g J₀ R₀ W V J R
  let Cc := compactlySupportedSmoothTangentSections (I := I) (M := M)
  let core (U : Cc) := (compactTangentTensorEquiv q U : TensorL2 1 0 q)
  have hcore (U Z : Cc) (t : Icc (0 : ℝ) T) :
      let μ := riemannianVolumeMeasure I M (g t)
      Integrable (fun x => φ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      Integrable (fun x => φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      J t (core U) (core Z) =
        ∫ x, φ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ ∧
      R t (core U) (core Z) = ∫ x, φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ := by
    dsimp only
    let Uφ := compactTangentMul (φ (c - t)) (φ (c - t)).contMDiff U
    let Uθ := compactTangentMul (θ (c - t)) (θ (c - t)).contMDiff U
    have hp := vectorL2FamilyMass_core q g hb hR hSc t Uφ Z
    have hd' := vectorL2FamilyMass_core q g hb hR hSc t Uθ Z
    have hm (f : C^∞⟮I, M; ℝ⟯) (x : M) :
        (g t).inner x ((compactTangentMul f f.contMDiff U).val x) (Z.val x) =
        f x * (g t).inner x (U.val x) (Z.val x) := by
      change (g t).inner x (f x • U.val x) (Z.val x) = _
      rw [map_smul]
      rfl
    have hr (x : M) :
        2 * ricciTensor (g t) x (Uφ.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (Uφ.val x) (Z.val x) =
        φ (c - t) x * (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) := by
      have hric : ricciTensor (g t) x (Uφ.val x) (Z.val x) =
          φ (c - t) x * ricciTensor (g t) x (U.val x) (Z.val x) := by
        change ricciTensor (g t) x (φ (c - t) x • U.val x) (Z.val x) = _
        rw [map_smul]
        rfl
      rw [hric, hm]
      ring
    have hiφ := hp.1.congr (ae_of_all _ (hm (φ (c - t))))
    have hiθ := hd'.1.congr (ae_of_all _ (hm (θ (c - t))))
    have hiR := hp.2.1.congr (ae_of_all _ hr)
    have hJφ : J₀ t (core Uφ) (core Z) =
        ∫ x, φ (c - t) x * (g t).inner x (U.val x) (Z.val x)
          ∂riemannianVolumeMeasure I M (g t) :=
      hp.2.2.1.trans (integral_congr_ae (ae_of_all _ (hm (φ (c - t)))))
    have hJθ : J₀ t (core Uθ) (core Z) =
        ∫ x, θ (c - t) x * (g t).inner x (U.val x) (Z.val x)
          ∂riemannianVolumeMeasure I M (g t) :=
      hd'.2.2.1.trans (integral_congr_ae (ae_of_all _ (hm (θ (c - t)))))
    have hRφ : R₀ t (core Uφ) (core Z) =
        ∫ x, φ (c - t) x * (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x))
          ∂riemannianVolumeMeasure I M (g t) :=
      hp.2.2.2.trans (integral_congr_ae (ae_of_all _ hr))
    have hw : W t (core U) = core Uφ :=
      vectorL2Mul_core q (φ (c - t)) (φ (c - t)).contMDiff A hA (ha t t.property) U
    have hv : V t (core U) = core Uθ :=
      vectorL2Mul_core q (θ (c - t)) (θ (c - t)).contMDiff B hB (hd t t.property) U
    refine ⟨hiφ, hiR.sub hiθ, ?_, ?_⟩
    · change J₀ t (W t (core U)) (core Z) = _
      rw [hw, hJφ]
    · change R₀ t (W t (core U)) (core Z) - J₀ t (V t (core U)) (core Z) = _
      rw [hw, hv, hRφ, hJθ, integral_sub hiR hiθ]
  exact hcore

/-- The original moving weighted mass and its rate on every completed vector pair. -/
theorem reversed_vectorL2WeightedMass_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (φ θ : ℝ → C^∞⟮I, M; ℝ⟯)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => φ p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hθ : ContinuousOn (fun p : ℝ × M => θ p.1 p.2)
      (D.regular ×ˢ (univ : Set M)))
    (hderiv : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun r => φ r x) (θ t x) t)
    {c T C KR KS A B : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (ha : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (c - t) x| ≤ A)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |θ (c - t) x| ≤ B) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let W := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (φ (c - t)) (φ (c - t)).contMDiff A hA (ha t t.property)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (θ (c - t)) (θ (c - t)).contMDiff B hB (hd t t.property)
    let J := fun t => (J₀ t).comp (W t)
    let R := fun t => (R₀ t).comp (W t) - (J₀ t).comp (V t)
    Continuous J ∧
    Continuous (fun p : Icc (0 : ℝ) T × (TensorL2 1 0 q × TensorL2 1 0 q) =>
      R p.1 p.2.1 p.2.2) ∧
    (∀ t a b, J t a b = J t b a) ∧
    (∀ (U Z : compactlySupportedSmoothTangentSections (I := I) (M := M))
        (t : Icc (0 : ℝ) T),
      let a := (compactTangentTensorEquiv q U : TensorL2 1 0 q)
      let b := (compactTangentTensorEquiv q Z : TensorL2 1 0 q)
      let μ := riemannianVolumeMeasure I M (g t)
      Integrable (fun x => φ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      Integrable (fun x => φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      J t a b = ∫ x, φ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ ∧
      R t a b = ∫ x, φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ) ∧
    (∀ (a b : TensorL2 1 0 q) (s t : Icc (0 : ℝ) T),
      J t a b - J s a b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) a b) ∧
    (∀ (a b : TensorL2 1 0 q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (pt r) a b) (R ⟨t, ht⟩ a b) (Icc 0 T) t) ∧
    ∃ L : ℝ, 1 ≤ L ∧ (∀ t, ‖J t‖ ≤ L ∧ ‖R t‖ ≤ L) ∧
      ∀ (s t : Icc (0 : ℝ) T), ‖J t - J s‖ ≤ L * |(t : ℝ) - (s : ℝ)| := by
  intro q g pt J₀ R₀ W V J R
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Cc := compactlySupportedSmoothTangentSections (I := I) (M := M)
  let core (U : Cc) := (compactTangentTensorEquiv q U : TensorL2 1 0 q)
  have hcore (U Z : Cc) (t : Icc (0 : ℝ) T) :
      let μ := riemannianVolumeMeasure I M (g t)
      Integrable (fun x => φ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      Integrable (fun x => φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x)) μ ∧
      J t (core U) (core Z) =
        ∫ x, φ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ ∧
      R t (core U) (core Z) = ∫ x, φ (c - t) x *
        (2 * ricciTensor (g t) x (U.val x) (Z.val x) +
          metricScalarAt (g t) x * (g t).inner x (U.val x) (Z.val x)) -
        θ (c - t) x * (g t).inner x (U.val x) (Z.val x) ∂μ := by
    exact weighted_mass_core S φ θ hA hB hb hR hSc ha hd U Z t
  obtain ⟨N, hN, hNb⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  let L := max 1 (N * (A + B))
  have hL : 1 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hNA : N * A ≤ L :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) hN0).trans (le_max_right _ _)
  have hNAB : N * (A + B) ≤ L := le_max_right _ _
  have hbound (t : Icc (0 : ℝ) T) (a b : TensorL2 1 0 q) :
      |J t a b| ≤ L * ‖a‖ * ‖b‖ ∧ |R t a b| ≤ L * ‖a‖ * ‖b‖ := by
    have hw : ‖W t a‖ ≤ A * ‖a‖ :=
      vectorL2Mul_bound q (φ (c - t)) (φ (c - t)).contMDiff A hA (ha t t.property) a
    have hv : ‖V t a‖ ≤ B * ‖a‖ :=
      vectorL2Mul_bound q (θ (c - t)) (θ (c - t)).contMDiff B hB (hd t t.property) a
    have hJW : |J₀ t (W t a) b| ≤ (N * A) * ‖a‖ * ‖b‖ := by
      calc
        _ ≤ N * ‖W t a‖ * ‖b‖ := (hNb t (W t a) b).1
        _ ≤ N * (A * ‖a‖) * ‖b‖ := by gcongr
        _ = _ := by ring
    have hRW : |R₀ t (W t a) b| ≤ (N * A) * ‖a‖ * ‖b‖ := by
      calc
        _ ≤ N * ‖W t a‖ * ‖b‖ := (hNb t (W t a) b).2.1
        _ ≤ N * (A * ‖a‖) * ‖b‖ := by gcongr
        _ = _ := by ring
    have hJV : |J₀ t (V t a) b| ≤ (N * B) * ‖a‖ * ‖b‖ := by
      calc
        _ ≤ N * ‖V t a‖ * ‖b‖ := (hNb t (V t a) b).1
        _ ≤ N * (B * ‖a‖) * ‖b‖ := by gcongr
        _ = _ := by ring
    constructor
    · exact hJW.trans (by gcongr)
    · change |R₀ t (W t a) b - J₀ t (V t a) b| ≤ _
      calc
        _ ≤ |R₀ t (W t a) b| + |J₀ t (V t a) b| := abs_sub _ _
        _ ≤ N * (A + B) * ‖a‖ * ‖b‖ := by nlinarith [hRW, hJV]
        _ ≤ L * ‖a‖ * ‖b‖ := by gcongr
  have hcc (U Z : Cc) :
      Continuous (fun t => J t (core U) (core Z)) ∧
      Continuous (fun t => R t (core U) (core Z)) := by
    have hm : ContinuousOn (fun p : ℝ × M =>
        (S.family.metric p.1).inner p.2 (U.val p.2) (Z.val p.2))
        (D.regular ×ˢ (univ : Set M)) := by
      intro p hp
      exact (hS.smoothMetric.pairSmoothAt
        (D.regular_isOpen.mem_nhds hp.1) ![U.val, Z.val]).continuousAt.continuousWithinAt
    have hmi := hφ.continuousOn.mul hm
    have hri := (hφ.continuousOn.mul
      (((hS.smoothMetric.ricciPair_continuousOn U.val Z.val).const_mul 2).add
        (hS.smoothMetric.metricScalar_continuousOn.mul hm))).sub (hθ.mul hm)
    have hjc := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
      S.family.metric (fun α i j =>
        (hS.smoothMetric.chartGramMatrix_contDiffOn Subset.rfl α i j).continuousOn)
      (fun r x => φ r x * (S.family.metric r).inner x (U.val x) (Z.val x))
      hmi (compactlySupportedSmoothTangentSections_support U)
      (fun r _ x hx => by
        have hz : U.val x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hz, ((S.family.metric r).inner x).map_zero₂, mul_zero])
    have hrc := continuousOn_integral_riemannianVolumeMeasure_of_compact_support
      S.family.metric (fun α i j =>
        (hS.smoothMetric.chartGramMatrix_contDiffOn Subset.rfl α i j).continuousOn)
      (fun r x => φ r x * (2 * ricciTensor (S.family.metric r) x (U.val x) (Z.val x) +
        metricScalarAt (S.family.metric r) x * (S.family.metric r).inner x (U.val x) (Z.val x)) -
        θ r x * (S.family.metric r).inner x (U.val x) (Z.val x))
      hri (compactlySupportedSmoothTangentSections_support U)
      (fun r _ x hx => by
        have hz : U.val x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [hz, ContinuousLinearMap.map_zero₂, mul_zero, add_zero, sub_zero])
    exact ⟨(hjc.comp_continuous (continuous_const.sub continuous_subtype_val)
        (fun t : Icc (0 : ℝ) T => hreg t t.property)).congr
          (fun t => (hcore U Z t).2.2.1.symm),
      (hrc.comp_continuous (continuous_const.sub continuous_subtype_val)
        (fun t : Icc (0 : ℝ) T => hreg t t.property)).congr
          (fun t => (hcore U Z t).2.2.2.symm)⟩
  have hpt : Continuous pt := continuous_projIcc (h := hT.le)
  have hcoreftc (U Z : Cc) (s t : Icc (0 : ℝ) T) :
      J t (core U) (core Z) - J s (core U) (core Z) =
        ∫ r in (s : ℝ)..(t : ℝ), R (pt r) (core U) (core Z) := by
    let F (r : ℝ) := ∫ x, φ (c - r) x * (g r).inner x (U.val x) (Z.val x)
      ∂riemannianVolumeMeasure I M (g r)
    have hF (r : ℝ) (hr : r ∈ uIcc (s : ℝ) (t : ℝ)) :
        HasDerivAt F (R (pt r) (core U) (core Z)) r := by
      have hr' : r ∈ Icc (0 : ℝ) T := (uIcc_subset_Icc s.property t.property) hr
      have hh := (forward_weight_variation S hS φ θ hφ hderiv U.val Z.val
        (compactlySupportedSmoothTangentSections_support U) (hreg r hr')).scomp r
        ((hasDerivAt_const r c).sub (hasDerivAt_id r))
      change HasDerivAt F _ r at hh
      apply hh.congr_deriv
      simp only [zero_sub, neg_smul, one_smul]
      rw [show pt r = ⟨r, hr'⟩ from projIcc_of_mem hT.le hr',
        (hcore U Z ⟨r, hr'⟩).2.2.2, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [g]
      ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((hcc U Z).2.comp hpt).intervalIntegrable s t)
    rw [(hcore U Z t).2.2.1, (hcore U Z s).2.2.1]
    exact he.symm
  have hcs (t : Icc (0 : ℝ) T) (U Z : Cc) :
      J t (core U) (core Z) = J t (core Z) (core U) := by
    rw [(hcore U Z t).2.2.1, (hcore Z U t).2.2.1]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [(g t).symm]
  have hf := completed_weight_variation hT core (denseRange_compactTangentTensorL2 q)
    J R L hL hbound (fun U Z => (hcc U Z).2) hcs hcoreftc
  obtain ⟨hJc, hRc, hs, ht, hder, hnorm, hlip⟩ := hf
  exact ⟨hJc, hRc, hs, hcore, ht, hder, L, hL, hnorm, hlip⟩

end DifferentialGeometry.PDE.RicciFlow
