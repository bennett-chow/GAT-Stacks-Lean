/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedForwardOrder
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Local strong limits of native killed scalar rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The actual killed scalar rows converge strongly and almost everywhere locally.
The bound is the original smooth row; equality to that row is a separate assertion. -/
def nativeLocalScalarRowLimitContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (U : ℕ → TopologicalSpace.Opens M)
    [∀ n, SigmaCompactSpace (U n)]
    (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A] : Prop :=
  let q := S.family.metric c
  let μA := riemannianVolumeMeasure I A (q.restrictOpen A)
  let R := (exists_unique_scalar_open_L2_restriction q A).choose
  let v := fun (n : ℕ) (t : Icc (0 : ℝ) T) =>
    R (scalarOpenL2Isometry q (U n) ((F n).scalarL2 (b n) t))
  ∃ w : Icc (0 : ℝ) T → Lp ℝ 2 μA,
    ∀ t : Icc (0 : ℝ) T,
      Tendsto (fun n => v n t) atTop (𝓝 (w t)) ∧
      (∀ᵐ x ∂μA, Tendsto (fun n => v n t x) atTop (𝓝 (w t x))) ∧
      (∀ᵐ x ∂μA, 0 ≤ w t x ∧ w t x ≤ k (c - t) (x : M)) ∧
      (∀ n, ∀ᵐ x ∂μA, 0 ≤ v n t x ∧ v n t x ≤ w t x) ∧
      (∀ n m, n ≤ m → ∀ᵐ x ∂μA, v n t x ≤ v m t x)


open private real_l2_pair from
  RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator in
private lemma monotone_dominated_l2_limit {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f : ℕ → Lp ℝ 2 μ) (b : Lp ℝ 2 μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hm : ∀ n m, n ≤ m → ∀ᵐ x ∂μ, f n x ≤ f m x)
    (hb : ∀ n, ∀ᵐ x ∂μ, f n x ≤ b x) :
    ∃ u : Lp ℝ 2 μ,
      Tendsto f atTop (𝓝 u) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ b x) ∧
      (∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x ∧ f n x ≤ u x) := by
  have hm' (n m : ℕ) : ∀ᵐ x ∂μ, n ≤ m → f n x ≤ f m x := by
    by_cases h : n ≤ m
    · exact (hm n m h).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ hx => (h hx).elim
  have hgood : ∀ᵐ x ∂μ, (∀ n, 0 ≤ f n x) ∧ Monotone (fun n => f n x) ∧
      (∀ n, f n x ≤ b x) := by
    filter_upwards [ae_all_iff.mpr hn, ae_all_iff.mpr (fun n => ae_all_iff.mpr (hm' n)),
      ae_all_iff.mpr hb] with x hx hm hb
    exact ⟨hx, hm, hb⟩
  let F : Y → ℝ := fun x => ⨆ n, f n x
  have hbounds : ∀ᵐ x ∂μ, (0 ≤ F x ∧ F x ≤ b x) ∧ (∀ n, f n x ≤ F x) := by
    filter_upwards [hgood] with x hx
    have hbd : BddAbove (range (fun n => f n x)) := ⟨b x, by
      rintro _ ⟨n, rfl⟩
      exact hx.2.2 n⟩
    have hl (n) : f n x ≤ F x := le_ciSup hbd n
    exact ⟨⟨(hx.1 0).trans (hl 0), ciSup_le hx.2.2⟩, hl⟩
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
    filter_upwards [hgood] with x hx
    apply tendsto_atTop_ciSup hx.2.1
    exact ⟨b x, by rintro _ ⟨n, rfl⟩; exact hx.2.2 n⟩
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => Lp.aestronglyMeasurable (f n)) hlim
  have hFL : MemLp F 2 μ := (Lp.memLp b).mono' hFm (hbounds.mono fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1.1]
    exact hx.1.2)
  let u := hFL.toLp F
  have hu : (u : Y → ℝ) =ᵐ[μ] F := hFL.coeFn_toLp
  have hD : Tendsto (fun n => ∫ x, (f n x - F x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hi : Integrable (fun x => b x * b x) μ := (Lp.memLp b).integrable_mul (Lp.memLp b)
    have hd := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (F := fun n x => (f n x - F x) ^ 2)
      (fun x => b x * b x)
      (fun n => ((Lp.aestronglyMeasurable (f n)).sub hFm).pow 2) hi
    have hd0 : Tendsto (fun n => ∫ x, (f n x - F x) ^ 2 ∂μ) atTop
        (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      apply hd
      · intro n
        filter_upwards [hgood, hbounds] with x hx hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : 0 ≤ b x - (F x - f n x) := by linarith [hx.1 n, hy.1.2]
        have h2 : 0 ≤ b x + (F x - f n x) := by linarith [hy.1.1, hy.1.2, hy.2 n]
        nlinarith [mul_nonneg h1 h2]
      · filter_upwards [hlim] with x hx
        simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          ((hx.sub (tendsto_const_nhds (x := F x))).pow 2)
    simpa only [integral_zero] using hd0
  have he (n : ℕ) : ‖f n - u‖ ^ 2 = ∫ x, (f n x - F x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, real_l2_pair]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (f n) u, hu] with x hx hux
    rw [hx, Pi.sub_apply, hux]
    ring
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hD
  change Tendsto (fun n => Real.sqrt (∫ x, (f n x - F x) ^ 2 ∂μ)) atTop
    (𝓝 (Real.sqrt 0)) at hnorm
  simp only [← he, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] at hnorm
  refine ⟨u, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm, ?_, ?_, ?_⟩
  · filter_upwards [hlim, hu] with x hx hux
    rwa [hux]
  · filter_upwards [hbounds, hu] with x hx hux
    rw [hux]
    exact hx.1
  · intro n
    filter_upwards [hgood, hbounds, hu] with x hx hy hux
    rw [hux]
    exact ⟨hx.1 n, hy.2 n⟩

open private scalar_extension_nonnegative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
private lemma extension_order (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (a b : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
    (h : ∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), a x ≤ b x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      scalarOpenL2Isometry q U a x ≤ scalarOpenL2Isometry q U b x := by
  have hn : ∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ (b - a) x := by
    filter_upwards [h, Lp.coeFn_sub b a] with x hx he
    rw [he]
    exact sub_nonneg.mpr hx
  have hp := scalar_extension_nonnegative q U (b - a) hn
  rw [map_sub] at hp
  filter_upwards [hp, Lp.coeFn_sub (scalarOpenL2Isometry q U b)
    (scalarOpenL2Isometry q U a)] with x hx he
  rw [he] at hx
  exact sub_nonneg.mp hx

private lemma extension_upper (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (a : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
    (k : M → ℝ) (hk : ∀ x, 0 ≤ k x)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), a x ≤ k (x : M)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, scalarOpenL2Isometry q U a x ≤ k x := by
  have he := scalarOpenL2Isometry_coe_of_ae q U a
    (fun x : U => min (a x) (k (x : M))) (ha.mono fun _ hx => (min_eq_left hx).symm)
  filter_upwards [he] with x hx
  rw [hx]
  by_cases hm : x ∈ U
  · rw [show x = (↑(⟨x, hm⟩ : U) : M) from rfl, Subtype.val_injective.extend_apply]
    exact min_le_right _ _
  · have hz : (Subtype.val : U → M).extend (fun x : U => min (a x) (k (x : M))) 0 x = 0 := by
      apply Function.extend_apply'
      rintro ⟨y, rfl⟩
      exact hm y.property
    rw [hz]
    exact hk x

open private ae_open from RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction in
private lemma restriction_upper (q : SmoothRiemannianMetric I M)
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (a : Lp ℝ 2 (riemannianVolumeMeasure I M q)) (k : M → ℝ)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M q, a x ≤ k x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I A (q.restrictOpen A),
      (exists_unique_scalar_open_L2_restriction q A).choose a x ≤ k (x : M) := by
  filter_upwards [(exists_unique_scalar_open_L2_restriction q A).choose_spec.1.1 a,
    ae_open q A _ ha] with x hx hk
  rwa [hx]

open private ae_open from RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction in
private lemma restriction_order (q : SmoothRiemannianMetric I M)
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M q, a x ≤ b x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I A (q.restrictOpen A),
      (exists_unique_scalar_open_L2_restriction q A).choose a x ≤
        (exists_unique_scalar_open_L2_restriction q A).choose b x := by
  filter_upwards [(exists_unique_scalar_open_L2_restriction q A).choose_spec.1.1 a,
    (exists_unique_scalar_open_L2_restriction q A).choose_spec.1.1 b,
    ae_open q A _ ha] with x hx hy hk
  rwa [hx, hy]

open private nested_backward_order volume_ac from
  RicciFlow.Geometry.Flow.RicciFlow.NativeNestedForwardOrder in
private lemma extended_backward_order
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT) :
    let q := S.family.metric c
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let R := (exists_unique_scalar_open_L2_restriction (q.restrictOpen U) W).choose
    ∀ (bU : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
      (bV : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V))),
      Js (R bU) = bV → (∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U), 0 ≤ bU x) →
      ∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        scalarOpenL2Isometry q V (FV.scalarL2 bV t) x ≤
          scalarOpenL2Isometry q U (FU.scalarL2 bU t) x := by
  intro q W _σW Js R bU bV hb hn t
  have ho := nested_backward_order S hS hT hKD hVU FU FV bU hn t
  have he : (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
      ((exists_unique_scalar_open_L2_restriction (q.restrictOpen U) W).choose bU) = bV := hb
  simp only [he] at ho
  have hac := volume_ac ((S.family.metric (c - t)).restrictOpen U) (q.restrictOpen U)
    (metricUniformEquivalentOn_symm (FU.metricBound (c - t)
      ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩))
  have hx := extension_order q U _ _ (hac.ae_le ho)
  have hex := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose_spec.1.2.2
    (Js.symm (FV.scalarL2 bV t))
  change scalarOpenL2Isometry q V (Js (Js.symm (FV.scalarL2 bV t))) = _ at hex
  have hex' := (congrArg (scalarOpenL2Isometry q V)
    (Js.apply_symm_apply (FV.scalarL2 bV t))).symm.trans hex
  filter_upwards [hx] with x hxx
  exact (congrArg (fun u : Lp ℝ 2 (riemannianVolumeMeasure I M q) => u x) hex').trans_le hxx

open private actual_row_restriction selected_scalar_below_row from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
open private selected_backward_positive from
  RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator in
open private scalar_extension_nonnegative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
open private precompact_scalar_l2 from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination in
/-- Increasing actual killed rows have strong local L2 limits at every proper clock. -/
theorem exists_native_local_scalar_row_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (hU : ∀ n, IsCompact (closure (U n : Set M))) (hmono : Monotone U)
    (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))] (fun x : U n => k c (x : M)))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M))) :
    nativeLocalScalarRowLimitContract S k hT U F b A := by
  classical
  unfold nativeLocalScalarRowLimitContract
  intro q μA R v
  have hreg (t : Icc (0 : ℝ) T) : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
  have hbn (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I (U n) (q.restrictOpen (U n)),
      0 ≤ b n x := by
    filter_upwards [hb n] with x hx
    rw [hx]
    exact (hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩) x).le
  have hn (n : ℕ) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μA, 0 ≤ v n t x := by
    have hp := selected_backward_positive (solutionOnRestrictOpen S (U n))
      (isSolutionOn_restrictOpen S hS (U n)) hT hKD (F n) (b n) (hbn n) t
    have he := scalar_extension_nonnegative q (U n) ((F n).scalarL2 (b n) t) hp
    exact ((exists_unique_scalar_open_L2_restriction q A).choose_spec.1.2.2.2.2.2 _ he).1
  have hupper (n : ℕ) (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂μA, v n t x ≤ k (c - t) (x : M) := by
    have hp := (selected_scalar_below_row S hS k hk hpos hheat (U n) (hU n) hT hKD
      (F n) (b n) (hb n) t).1
    have he := extension_upper q (U n) ((F n).scalarL2 (b n) t) (k (c - t))
      (fun x => (hpos _ (hreg t) x).le) hp
    exact restriction_upper q A _ _ he
  have hm (n m : ℕ) (hnm : n ≤ m) (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂μA, v n t x ≤ v m t x := by
    have hc := actual_row_restriction q (k c) (hmono hnm) (b m) (b n) (hb m) (hb n)
    have he := extended_backward_order S hS hT hKD (hmono hnm) (F m) (F n)
      (b m) (b n) hc (hbn m) t
    exact restriction_order q A _ _ he
  have hex (t : Icc (0 : ℝ) T) : ∃ u : Lp ℝ 2 μA,
      Tendsto (fun n => v n t) atTop (𝓝 u) ∧
      (∀ᵐ x ∂μA, Tendsto (fun n => v n t x) atTop (𝓝 (u x))) ∧
      (∀ᵐ x ∂μA, 0 ≤ u x ∧ u x ≤ k (c - t) (x : M)) ∧
      (∀ n, ∀ᵐ x ∂μA, 0 ≤ v n t x ∧ v n t x ≤ u x) ∧
      (∀ n m, n ≤ m → ∀ᵐ x ∂μA, v n t x ≤ v m t x) := by
    obtain ⟨B, hB⟩ := precompact_scalar_l2 q (k (c - t)) hA A subset_closure
    have hdom (n : ℕ) : ∀ᵐ x ∂μA, v n t x ≤ B x := by
      filter_upwards [hupper n t, hB] with x hx he
      rwa [he]
    obtain ⟨u, hstrong, hae, hub, hnu⟩ := monotone_dominated_l2_limit (fun n => v n t) B
      (fun n => hn n t) (fun n m hnm => hm n m hnm t) hdom
    refine ⟨u, hstrong, hae, ?_, hnu, fun n m hnm => hm n m hnm t⟩
    filter_upwards [hub, hB] with x hx he
    exact ⟨hx.1, hx.2.trans_eq he⟩
  choose w hw using hex
  exact ⟨w, hw⟩

end DifferentialGeometry.PDE.RicciFlow
end
