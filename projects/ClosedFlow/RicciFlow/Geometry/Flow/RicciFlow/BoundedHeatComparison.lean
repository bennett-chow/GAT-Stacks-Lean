/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MaximumPrinciple.CutoffComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LocalCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LocalRicciBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity

/-!
# Bounded heat comparison on complete Ricci flows

A bounded-above heat subsolution with nonpositive initial values stays nonpositive.
Two heat solutions with the same initial values agree if their difference is bounded.
Both statements use the canonical Ricci-flow metric and Laplacian, allow arbitrary
closed time intervals, and require only continuity at their endpoints.

No global curvature bound is assumed. Completeness and continuity put fixed-radius
moving balls in a compact set on each compact time interval. The local Ricci bound
on that set and the pinned Calabi support theorem give compact distance cutoffs
whose absolute heat-operator and gradient-ratio errors tend to zero.
-/

noncomputable section

open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem subsolution_nonpos_at_regular_endpoint
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (u : ℝ → M → ℝ)
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_time : ∀ t ∈ Ioc 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hu_space : ∀ t ∈ Ioc 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x,
      deriv (fun s => u s x) t ≤ laplacianAt (I := I) (flowG (I := I) S) t (u t) x)
    (huB : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ B) (hinit : ∀ x, u 0 x ≤ 0)
    (O : M) : u T O ≤ 0 := by
  obtain ⟨K, hK, hRic⟩ := exists_ricci_bound_on_distance_ball_on_compact
    S hS isCompact_Icc hslab hcomplete O 1
  obtain ⟨C, hC, hprofile⟩ := DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_sq
  let d := DifferentialGeometry.Analysis.CutoffProfile.derivBound
  let L := 2 * (Module.finrank ℝ E - 1 : ℝ) * d ^ 2 + K
  let F : ℝ → ℝ := fun a => B * (d * (a * L + a ^ 2) + 2 * (C * a ^ 2)) * T
  have hd : 0 ≤ d := DifferentialGeometry.Analysis.CutoffProfile.derivBound_nonneg
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hL : 0 ≤ L := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hn)) (sq_nonneg _)) hK
  have hbound : ∀ a : ℝ, 0 < a → a < 1 → u T O ≤ F a := by
    intro a ha ha1
    let χ : ℝ → M → ℝ := fun s y => DifferentialGeometry.Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y)
    let δ := d * (a * L + a ^ 2)
    let ε := C * a ^ 2
    have hδ : 0 ≤ δ := mul_nonneg hd (add_nonneg (mul_nonneg ha.le hL) (sq_nonneg a))
    have hε : 0 ≤ ε := mul_nonneg hC (sq_nonneg a)
    obtain ⟨A, hA, hsupp⟩ := exists_compact_distance_cutoff_support S.base.metric
      hS.smoothMetric.metricTensor_cont isCompact_Icc hslab hcomplete O ha
    have hcont := continuousOn_distance_cutoff S.base.metric ordConnected_Icc
      (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete O a
    have hcut := _root_.RicciFlow.Analysis.Parabolic.cutoff_subsolution_le
      (flowG (I := I) S) (fun _ y => (0 : TangentSpace I y)) hB
      (add_nonneg hδ (mul_nonneg (by norm_num) hε)) χ u A hA
      (fun _ _ _ => (DifferentialGeometry.Analysis.CutoffProfile.evalue_mem_Icc _).1)
      hsupp
      ((hcont.mul hu_cont).mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ A)))
      hu_cont (fun t ht x => (hu_time t ht x).differentiableWithinAt)
      (fun t ht x => (hu_space t ht).mdifferentiable (by norm_num) x)
      (fun t ht x => (gradientFun_contMDiffAt_one (S.base.metric t)
        (hu_space t ht).contMDiffAt).mdifferentiableAt (by norm_num))
      (fun t ht x => ?_) huB
      (fun x => mul_nonpos_of_nonneg_of_nonpos
        (DifferentialGeometry.Analysis.CutoffProfile.evalue_mem_Icc _).1 (hinit x))
      (fun t ht x _ _ => ?_)
    · have hself : χ T O = 1 := by
        simp only [χ, riemannianEDistOf_self, mul_zero]
        exact DifferentialGeometry.Analysis.CutoffProfile.evalue_one_of_le (by norm_num)
      simpa only [hself, one_mul, δ, ε, F] using hcut T ⟨hT, le_rfl⟩ O
    · unfold parabolicOperatorWithDrift heatOperatorWithDrift
      rw [(hu_time t ht x).derivWithin ((uniqueDiffOn_Icc ht.1) t ⟨ht.1.le, le_rfl⟩),
        driftTerm_zero_drift, add_zero]
      exact sub_nonpos.mpr (hPu t ht x)
    · simpa only [δ, ε, d, L, div_one, mul_one, gradientAt, flowG] using
        distance_cutoff_lower_support_with_gradient_ratio S hS (hregular ht) ht.1
          (hcomplete t ⟨ht.1.le, ht.2⟩) O (by norm_num : (0 : ℝ) < 1) hK
          (fun y hy v => (le_abs_self _).trans (hRic t ⟨ht.1.le, ht.2⟩ y hy.le v))
          ha.le (by simpa only [mul_one] using ha1) hprofile x
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with a ha ha1
    exact ⟨ha, ha1⟩
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [F, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, mul_zero] using
      (hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (hsmall.mono fun a ha => hbound a ha.1 ha.2)

private theorem bounded_subsolution_nonpos_from_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (u : ℝ → M → ℝ)
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_time : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hu_space : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hPu : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s => u s x) t ≤ laplacianAt (I := I) (flowG (I := I) S) t (u t) x)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ B)
    (hinit : ∀ x, u 0 x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ 0 := by
  by_cases hzero : T = 0
  · intro t ht x
    have ht0 : t = 0 := le_antisymm (hzero ▸ ht.2) ht.1
    simpa only [ht0] using hinit x
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
  obtain ⟨B, hB⟩ := hbounded
  have hinner : ∀ t ∈ Ioo 0 T, ∀ x, u t x ≤ 0 := by
    intro t ht x
    have hI : Icc 0 t ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht.2.le⟩
    have hJ : Ioc 0 t ⊆ Ioo 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact subsolution_nonpos_at_regular_endpoint S hS ht.1.le (le_max_right B 0)
      (hI.trans hslab) (hJ.trans hregular) (fun s hs => hcomplete s (hI hs)) u
      (hu_cont.mono (Set.prod_mono hI Set.Subset.rfl))
      (fun s hs => hu_time s (hJ hs)) (fun s hs => hu_space s (hJ hs))
      (fun s hs => hPu s (hJ hs))
      (fun s hs y => (hB s (hI hs) y).trans (le_max_left B 0)) hinit x
  intro t ht x
  have hcont : ContinuousOn (fun s => u s x) (Icc 0 T) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, Set.mem_univ x⟩)
  have hclosure : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hTpos.ne
  have hcont' : ContinuousOn (fun s => u s x) (closure (Ioo 0 T)) := hclosure ▸ hcont
  exact le_on_closure (fun s hs => hinner s hs x) hcont' continuousOn_const (hclosure ▸ ht)

/-- Bounded-above heat subsolutions on a complete Ricci flow preserve nonpositivity.
Only continuity is required at the two time endpoints. The interior slices are `C²`
and time-differentiable. No global curvature bound or connectedness assumption is used. -/
theorem bounded_heat_subsolution_nonpos_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a b : ℝ} (hab : a ≤ b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (u : ℝ → M → ℝ)
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hPu : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacianAt (I := I) (flowG (I := I) S) t (u t) x)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, u t x ≤ B)
    (hinit : ∀ x, u a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ 0 := by
  let v : ℝ → M → ℝ := fun t x => u (t + a) x
  have hI : ∀ t ∈ Icc 0 (b - a), t + a ∈ Icc a b := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2]
  have hJ : ∀ t ∈ Ioo 0 (b - a), t + a ∈ Ioo a b := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2]
  have hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2)
      (Icc 0 (b - a) ×ˢ univ) :=
    hu_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hI p.1 hp.1, hp.2⟩)
  have hvt : ∀ t ∈ Ioo 0 (b - a), ∀ x, DifferentiableAt ℝ (fun s => v s x) t := by
    intro t ht x
    exact (hu_time (t + a) (hJ t ht) x).comp t (differentiableAt_id.add_const a)
  have hPv : ∀ t ∈ Ioo 0 (b - a), ∀ x,
      deriv (fun s => v s x) t ≤
        laplacianAt (I := I) (flowG (I := I) (S.timeShift a)) t (v t) x := by
    intro t ht x
    have hd := ((hu_time (t + a) (hJ t ht) x).hasDerivAt.comp t
      ((hasDerivAt_id t).add_const a)).deriv
    have hd' : deriv (fun s => v s x) t = deriv (fun s => u s x) (t + a) := by
      simpa only [v, mul_one, Function.comp_def, id_eq] using hd
    rw [hd']
    exact hPu (t + a) (hJ t ht) x
  have hvbound : ∃ B : ℝ, ∀ t ∈ Icc 0 (b - a), ∀ x, v t x ≤ B := by
    obtain ⟨B, hB⟩ := hbounded
    exact ⟨B, fun t ht x => hB (t + a) (hI t ht) x⟩
  have h := bounded_subsolution_nonpos_from_zero (S.timeShift a) (isSolutionOn_timeShift hS a)
    (sub_nonneg.mpr hab) (fun t ht => hslab (hI t ht)) (fun t ht => hregular (hJ t ht))
    (fun t ht => hcomplete (t + a) (hI t ht)) v hvc hvt
    (fun t ht => hu_space (t + a) (hJ t ht)) hPv hvbound
    (fun x => by simpa only [v, zero_add] using hinit x)
  intro t ht x
  have ht' : t - a ∈ Icc 0 (b - a) := by constructor <;> linarith only [ht.1, ht.2]
  simpa only [v, sub_add_cancel] using h (t - a) ht' x

private theorem heat_le_of_bounded_sub_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a b : ℝ} (hab : a ≤ b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (u v : ℝ → M → ℝ)
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hv_cont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hv_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (v t))
    (hu_eq : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s => u s x) (laplacianAt (I := I) (flowG (I := I) S) t (u t) x) t)
    (hv_eq : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s => v s x) (laplacianAt (I := I) (flowG (I := I) S) t (v t) x) t)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, u t x - v t x ≤ B)
    (hinit : ∀ x, u a x ≤ v a x) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ v t x := by
  have hdiff := bounded_heat_subsolution_nonpos_of_complete S hS hab hslab hregular
    hcomplete (fun t x => u t x - v t x) (hu_cont.sub hv_cont)
    (fun t ht x => ((hu_eq t ht x).sub (hv_eq t ht x)).differentiableAt)
    (fun t ht => (hu_space t ht).sub (hv_space t ht))
    (fun t ht x => ?_) hbounded (fun x => sub_nonpos.mpr (hinit x))
  · intro t ht x
    exact sub_nonpos.mp (hdiff t ht x)
  · have hLap := laplacianAt_sub (I := I) (flowG (I := I) S) t (x := x)
      (fun y => (hu_space t ht).mdifferentiable (by norm_num) y)
      (fun y => (hv_space t ht).mdifferentiable (by norm_num) y)
      ((gradientFun_contMDiffAt_one (S.base.metric t)
        (hu_space t ht).contMDiffAt).mdifferentiableAt (by norm_num))
      ((gradientFun_contMDiffAt_one (S.base.metric t)
        (hv_space t ht).contMDiffAt).mdifferentiableAt (by norm_num))
    exact (((hu_eq t ht x).sub (hv_eq t ht x)).deriv.trans hLap.symm).le

/-- Two heat solutions on a complete Ricci flow with the same continuous initial
value coincide if their difference is bounded. Neither solution needs a global
bound separately. There is no global curvature assumption or endpoint derivative
assumption. -/
theorem heat_eq_of_bounded_sub_of_initial_eq_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a b : ℝ} (hab : a ≤ b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (u v : ℝ → M → ℝ)
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hv_cont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hv_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (v t))
    (hu_eq : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s => u s x) (laplacianAt (I := I) (flowG (I := I) S) t (u t) x) t)
    (hv_eq : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun s => v s x) (laplacianAt (I := I) (flowG (I := I) S) t (v t) x) t)
    (hbounded : ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, |u t x - v t x| ≤ B)
    (hinit : ∀ x, u a x = v a x) :
    ∀ t ∈ Icc a b, ∀ x, u t x = v t x := by
  obtain ⟨B, hB⟩ := hbounded
  have huv := heat_le_of_bounded_sub_of_complete S hS hab hslab hregular hcomplete u v
    hu_cont hv_cont hu_space hv_space hu_eq hv_eq
    ⟨B, fun t ht x => (le_abs_self _).trans (hB t ht x)⟩ (fun x => (hinit x).le)
  have hvu := heat_le_of_bounded_sub_of_complete S hS hab hslab hregular hcomplete v u
    hv_cont hu_cont hv_space hu_space hv_eq hu_eq
    ⟨B, fun t ht x => (le_abs_self _).trans (by simpa only [abs_sub_comm] using hB t ht x)⟩
    (fun x => (hinit x).ge)
  intro t ht x
  exact le_antisymm (huv t ht x) (hvu t ht x)

end RicciFlow.Geometry.Flow
