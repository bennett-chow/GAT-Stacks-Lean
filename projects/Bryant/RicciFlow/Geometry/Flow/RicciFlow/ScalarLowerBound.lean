/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarTraceEstimate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.Scalar

/-!
# Sharp scalar lower bounds on compact Ricci flows (ER-RICCI-scalar-lower)

Source: Bamler arXiv:2008.07093v3 Lem_lower_scal; integrated lem:scalar-lower.
The denominator is proved strictly positive, not assumed. Only interior PDE
times are required, with the final slice recovered by continuity. The actual
finite-infimum and ancient conclusions use explicit interval/regular coverage.
Nonempty M is essential for the numerical denominator assertion. No global
curvature bound is imposed on an ancient flow.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section Flow
variable [I.Boundaryless] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private theorem scalar_comparison_zero_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T c : ℝ} (hT : 0 < T)
    (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : ∀ t ∈ Icc 0 T, 0 < t → t ∈ D.regular)
    (hden : ∀ t ∈ Icc 0 T, 0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * c * t)
    (hinit : ∀ x, c ≤ S.scalar 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, scalarLowerBarrier (Module.finrank ℝ E) c t ≤ S.scalar t x := by
  let n : ℝ := Module.finrank ℝ E
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (NeZero.ne (Module.finrank ℝ E))
  have hcont_scalar : ContinuousOn (fun p : ℝ × M => S.scalar p.1 p.2)
      (spacetimeSlab (M := M) T) := hS.scalarCont.mono (prod_mono hslab Subset.rfl)
  have hcont_barrier : ContinuousOn (scalarLowerBarrier n c) (Icc 0 T) := by
    unfold scalarLowerBarrier
    exact continuousOn_const.div (by fun_prop) (fun t ht => (hden t ht).ne')
  obtain ⟨K,hK⟩ := exists_scalarLowerReaction_lipschitzOn_valueSet n T S.scalar
    (scalarLowerBarrier n c)
    (scalarWeakMaximumPrincipleValueSet_isCompact T S.scalar (scalarLowerBarrier n c)
      hcont_scalar hcont_barrier)
  have hreg := scalarRegularityOfSmooth S (smoothOfSolution S hS) (flowG S) T n c K
    hslab (fun _ _ => rfl) (fun t ht => (hden t ht).ne')
  exact scalar_curvature_lower_bound_of_scalarEvolution_of_regularity
    (flowG S) T n c hT hn S.scalar
    (fun t x => laplacianAt (flowG S) t (S.scalar t) x)
    (fun t x => normSq0S (S.family.metric t) x 2 (S.ricci t x)) K
    hslab hregular hden hreg (scalar_curvature_evolution S hS)
    (ScalarLaplacianRealizesHeatOperatorOn.of_laplacianAt (fun _ _ _ => rfl))
    (fun t _ x => scalar_sq_div_finrank_le_ricciNormSq S t x) hinit hK

/-- The sharp scalar ODE denominator stays positive on every genuine compact Ricci-flow slab.
Nonemptiness is essential for this numerical conclusion. -/
theorem scalar_ode_denominator_pos_zero [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T c : ℝ} (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hinit : ∀ x, c ≤ S.scalar 0 x) :
    ∀ t ∈ Icc 0 T, 0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * c * t := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  by_cases hc : 0 < c
  · have hT : T < scalarBlowupTime n c := by
      by_contra hnot
      have hpole : scalarBlowupTime n c ≤ T := le_of_not_gt hnot
      have hcont : ContinuousOn (fun p : ℝ × M => S.scalar p.1 p.2)
          (spacetimeSlab (M := M) T) := hS.scalarCont.mono (prod_mono hslab Subset.rfl)
      obtain ⟨B,hB⟩ := ScalarBoundedAboveOnSlab.of_continuousOn hcont
      obtain ⟨u,hu,hup,hbu⟩ := exists_lt_scalarLowerBarrier_before_blowup hn hc B
      have huT : u < T := hup.trans_le hpole
      have hs : Icc 0 u ⊆ D.carrier := fun t ht => hslab ⟨ht.1, ht.2.trans huT.le⟩
      have hr : ∀ t ∈ Icc 0 u, 0 < t → t ∈ D.regular :=
        fun t ht ht0 => hregular ⟨ht0, ht.2.trans_lt huT⟩
      have hd := scalarLowerBarrier_denominator_pos_on_Icc_of_lt_blowup hn hc hup
      have hl := scalar_comparison_zero_slab S hS hu hs hr hd hinit u ⟨hu.le,le_rfl⟩
      let x : M := Classical.choice inferInstance
      exact (not_lt_of_ge ((hl x).trans (hB u ⟨hu.le,huT.le⟩ x))) hbu
    exact scalarLowerBarrier_denominator_pos_on_Icc_of_lt_blowup hn hc hT
  · intro t ht
    have hcn : c ≤ 0 := le_of_not_gt hc
    have hprod : (2/n)*c*t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcn) ht.1
    change 0 < 1-(2/n)*c*t
    linarith

private theorem le_at_right_endpoint_of_le_Ico {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ r ∈ Ico a b, f r ≤ g r) : f b ≤ g b := by
  have hf' := hf b ⟨hab.le,le_rfl⟩
  have hg' := hg b ⟨hab.le,le_rfl⟩
  rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hab] at hf' hg'
  have hsub : 𝓝[<] b ≤ 𝓝[≤] b := nhdsWithin_mono b Iio_subset_Iic_self
  apply le_of_tendsto_of_tendsto (hf'.mono_left hsub) (hg'.mono_left hsub)
  have hmem : Ico a b ∈ 𝓝[<] b := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hab]
    exact self_mem_nhdsWithin
  filter_upwards [hmem] with r hr
  exact h r hr

private theorem scalar_comparison_zero_interior
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T c : ℝ} (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hd : ∀ r ∈ Icc 0 T, 0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * c * r)
    (hinit : ∀ x, c ≤ S.scalar 0 x) :
    ∀ t ∈ Ico 0 T, ∀ x, scalarLowerBarrier (Module.finrank ℝ E) c t ≤ S.scalar t x := by
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with hzero | ht0
  · simpa [← hzero] using hinit x
  · have hs : Icc 0 t ⊆ D.carrier := fun r hr => hslab ⟨hr.1,hr.2.trans ht.2.le⟩
    have hr : ∀ r ∈ Icc 0 t, 0 < r → r ∈ D.regular :=
      fun r hr hr0 => hregular ⟨hr0,hr.2.trans_lt ht.2⟩
    exact scalar_comparison_zero_slab S hS ht0 hs hr
      (fun r hr => hd r ⟨hr.1,hr.2.trans ht.2.le⟩) hinit t ⟨ht0.le,le_rfl⟩ x

omit [I.Boundaryless] [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem scalar_continuousOn_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hslab : Icc a b ⊆ D.carrier) (x : M) :
    ContinuousOn (fun r : ℝ => S.scalar r x) (Icc a b) := by
  have hmap : Continuous (fun r : ℝ => (r,x)) := continuous_id.prodMk continuous_const
  have hmaps : MapsTo (fun r : ℝ => (r,x)) (Icc a b) (D.carrier ×ˢ (univ : Set M)) :=
    fun r hr => ⟨hslab hr,mem_univ x⟩
  let F : ℝ × M → ℝ := fun p => S.scalar p.1 p.2
  have hF : ContinuousOn F (D.carrier ×ˢ (univ : Set M)) := hS.scalarCont
  have hc : ContinuousOn (F ∘ fun r : ℝ => (r,x)) (Icc a b) :=
    ContinuousOn.comp hF hmap.continuousOn hmaps
  exact hc

/-- Sharp scalar comparison through the final slice; only interior PDE times are required. -/
theorem scalar_lower_bound_zero_slab [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T c : ℝ} (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hinit : ∀ x, c ≤ S.scalar 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, scalarLowerBarrier (Module.finrank ℝ E) c t ≤ S.scalar t x := by
  have hd := scalar_ode_denominator_pos_zero S hS hslab hregular hinit
  have hint := scalar_comparison_zero_interior S hS hslab hregular hd hinit
  intro t ht x
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact hint t ⟨ht.1,hlt⟩ x
  subst t
  rcases eq_or_lt_of_le ht.1 with hzero | hT
  · simpa [← hzero] using hinit x
  have hbar : ContinuousOn (scalarLowerBarrier (Module.finrank ℝ E) c) (Icc 0 T) := by
    unfold scalarLowerBarrier
    exact continuousOn_const.div (by fun_prop) (fun r hr => (hd r hr).ne')
  exact le_at_right_endpoint_of_le_Ico hT hbar (scalar_continuousOn_slab S hS hslab x)
    (fun r hr => hint r hr x)

/-- Sharp scalar lower bound on an arbitrary closed slab, with the denominator proved positive. -/
theorem scalar_lower_bound_slab [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hinit : ∀ x, c ≤ S.scalar a x) :
    ∀ t ∈ Icc a b,
      0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * c * (t-a) ∧
      ∀ x, c/(1 - (2 / (Module.finrank ℝ E : ℝ)) * c * (t-a)) ≤ S.scalar t x := by
  let S' := S.timeShift a
  have hS' := isSolutionOn_timeShift hS a
  have hs : Icc 0 (b-a) ⊆ (D.timeShift a).carrier := by
    intro t ht
    exact hslab ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hr : Ioo 0 (b-a) ⊆ (D.timeShift a).regular := by
    intro t ht
    exact hregular ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hi : ∀ x, c ≤ S'.scalar 0 x := by simpa [S'] using hinit
  intro t ht
  have hta : t-a ∈ Icc 0 (b-a) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨scalar_ode_denominator_pos_zero S' hS' hs hr hi (t-a) hta, ?_⟩
  have h := scalar_lower_bound_zero_slab S' hS' hs hr hi (t-a) hta
  simpa [scalarLowerBarrier,S'] using h


/-- Universal negative scalar barrier measured from any earlier compact slice. -/
theorem scalar_lower_bound_from_earlier_slice [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a t : ℝ} (hat : a < t) (hslab : Icc a t ⊆ D.carrier)
    (hregular : Ioo a t ⊆ D.regular) (x : M) :
    -(Module.finrank ℝ E : ℝ)/(2*(t-a)) < S.scalar t x := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set M).Nonempty)
    (scalarSmoothOfSolution S a).continuous.continuousOn
  have hb := scalar_lower_bound_slab S hS hslab hregular
    (fun z => hy (mem_univ z)) t ⟨hat.le,le_rfl⟩
  apply lt_of_lt_of_le ?_ (hb.2 x)
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  change -n/(2*(t-a)) < S.scalar a y/(1-(2/n)*S.scalar a y*(t-a))
  rw [div_lt_div_iff₀ (by positivity) hb.1]
  have he : -n*(1-(2/n)*S.scalar a y*(t-a)) = -n+2*S.scalar a y*(t-a) := by
    field_simp
    ring
  rw [he]
  nlinarith

/-- Finite past endpoint bound. The endpoint itself need not belong to the flow domain. -/
theorem scalar_lower_bound_from_finite_past [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {α t : ℝ} (hαt : α < t) (hslab : Ioc α t ⊆ D.carrier)
    (hregular : Ioo α t ⊆ D.regular) (x : M) :
    -(Module.finrank ℝ E : ℝ)/(2*(t-α)) ≤ S.scalar t x := by
  have hc : ContinuousAt (fun a : ℝ => -(Module.finrank ℝ E : ℝ)/(2*(t-a))) α :=
    continuousAt_const.div (by fun_prop) (by positivity)
  apply le_of_tendsto_of_tendsto
    (hc.tendsto.mono_left (show 𝓝[>] α ≤ 𝓝 α from nhdsWithin_le_nhds)) tendsto_const_nhds
  have hmem : Ioo α t ∈ 𝓝[>] α := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hαt]
    exact self_mem_nhdsWithin
  filter_upwards [hmem] with a ha
  exact (scalar_lower_bound_from_earlier_slice S hS ha.2
    (fun r hr => hslab ⟨ha.1.trans_le hr.1,hr.2⟩)
    (fun r hr => hregular ⟨ha.1.trans hr.1,hr.2⟩) x).le

/-- Nonnegative scalar curvature on an actual compact ancient flow. -/
theorem scalar_nonneg_of_ancient [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (hslab : Iic t ⊆ D.carrier) (hregular : Iio t ⊆ D.regular) (x : M) :
    0 ≤ S.scalar t x := by
  have hlim : Tendsto (fun r : ℝ => -(Module.finrank ℝ E : ℝ)/(2*r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have h := scalar_lower_bound_from_earlier_slice S hS (by linarith : t-r<t)
    (fun s hs => hslab hs.2) (fun s hs => hregular hs.2) x
  simpa only [sub_sub_cancel] using h.le

/-- The finite infimum formulation for a genuine interval of Ricci-flow times. -/
theorem scalar_lower_bound_csInf [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hbelow : BddBelow D.carrier) {t : ℝ} (ht : t ∈ D.carrier)
    (hstart : sInf D.carrier < t) (x : M) :
    -(Module.finrank ℝ E : ℝ)/(2*(t-sInf D.carrier)) ≤ S.scalar t x := by
  have hne : D.carrier.Nonempty := ⟨t,ht⟩
  have hslab : Ioc (sInf D.carrier) t ⊆ D.carrier := by
    intro r hr
    obtain ⟨a,ha,har⟩ := (csInf_lt_iff hbelow hne).mp hr.1
    exact hinterval.out ha ht ⟨har.le,hr.2⟩
  have hreg : Ioo (sInf D.carrier) t ⊆ D.regular := by
    intro r hr
    apply hregular
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (Ioo_mem_nhds hr.1 hr.2) (fun s hs => hslab ⟨hs.1,hs.2.le⟩)
  exact scalar_lower_bound_from_finite_past S hS hstart hslab hreg x

/-- The minus-infinity infimum formulation, with no global curvature bound. -/
theorem scalar_nonneg_of_not_bddBelow [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hbelow : ¬ BddBelow D.carrier) {t : ℝ} (ht : t ∈ D.carrier) (x : M) :
    0 ≤ S.scalar t x := by
  have hslab : Iic t ⊆ D.carrier := by
    intro r hr
    obtain ⟨a,ha,har⟩ := not_bddBelow_iff.mp hbelow r
    exact hinterval.out ha ht ⟨har.le,hr⟩
  have hreg : Iio t ⊆ D.regular := by
    intro r hr
    apply hregular
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (Iio_mem_nhds hr) (Iio_subset_Iic_self.trans hslab)
  exact scalar_nonneg_of_ancient S hS hslab hreg x


end Flow
end DifferentialGeometry.PDE.RicciFlow
