/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Structure.AlmostStaticScalarCriterion
import RicciFlow.Bamler.Entropy.PointedRicciEnergyBound
import RicciFlow.Bamler.Regularity.LowDimensionalRadius
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Almost staticity of codimension-two bad rows (`Cl_eps_static`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_eps_static`
(line 5900) in the proof of `Prop_eps_reg_codim_2` (lines 5876–5915).

* `CodimTwoBadRow.ricciEnergy_le`: the uniform `∫∫ |Ric|²` bound on
  `[T - 2θ, T - θ]` (the use of `Prop_improved_L2`, line 5907). It follows from
  `d/dt ∫ R dν = 2 ∫ |Ric|² dν`, the sharp bound `∫ R dν_t ≤ n / (2 (T - t))`
  and the scalar lower bound coming from the long past of the window.
* `CodimTwoFlatLimitScalarStatement`: the single open child, the limit step
  (`eq_F_convergence_codim_2`, `Thm_limit_from_strong_splitting`, lines
  5910–5914): the scalar mean, averaged over `[T - 2θ, T - θ]`, tends to zero.
* `codimTwoAlmostStatic_of_children`: the claim over that child. The scalar
  lower bound, the Ricci energy, the scalar means and the diagonal choice of
  `δᵢ` are proved here (lines 5915–5922).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRow.{u} n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The open child -/

/-- **Child (limit step, lines 5910–5914).** Along bad rows with tolerances
tending to zero, a uniform Ricci energy bound on `[T - 2θ, T - θ]` forces the
time integral of the scalar mean over that band to tend to zero (only the upper
side is asserted). Source route: the `𝔽`-limit `eq_F_convergence_codim_2`
exists after passing to subsequences; `Thm_limit_from_strong_splitting` with
`n - 1` coordinates makes the regular part `ℛ` flat, so `R → 0` locally smoothly
on `Uᵢ`; `ν^∞_t(𝒮_t) = 0` for almost every `t` gives `∫ νᵢ_t(Mᵢ \ Uᵢ) dt → 0`;
Cauchy–Schwarz with `R² ≤ n |Ric|²` and the energy bound controls the rest.
Since every subsequence of bad rows is again such a sequence, the subsequential
source statement is equivalent to this eventual one. -/
def CodimTwoFlatLimitScalarStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRow.{u} n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ θ ∈ Ioc (0 : ℝ) (1 / 4), ∀ C : ℝ,
      (∀ i, IntegrableOn (fun t => ∫ x,
          normSq0S ((X i).S.base.metric t) x 2 (metricRicciAt ((X i).S.base.metric t) x)
            ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t)
          (Icc ((X i).T - 2 * θ) ((X i).T - θ)) ∧
        (∫ t in ((X i).T - 2 * θ)..((X i).T - θ), ∫ x,
          normSq0S ((X i).S.base.metric t) x 2 (metricRicciAt ((X i).S.base.metric t) x)
            ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t) ≤ C) →
      ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        (∫ t in ((X i).T - 2 * θ)..((X i).T - θ), ∫ x,
          metricScalarAt ((X i).S.base.metric t) x
            ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t) ≤ η

/-! ## Generic step: a later scalar average gives almost staticity -/

section Generic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Any dimension: a long past gives the scalar lower bound, and a bound on the
time integral of the scalar mean on a later interval gives the final scalar
mean, hence all three almost-static conditions at unit radius. -/
theorem almostStatic_of_later_scalar_integral
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a T η u v : ℝ} (p : M) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ J.regular) (hslab : Ioc a T ⊆ J.carrier)
    (hη : η ∈ Ioo (0 : ℝ) 1)
    (hpast : (Module.finrank ℝ E : ℝ) / (2 * η) ≤ splittingStart T η 1 - a)
    (hu : splittingEnd T η 1 ≤ u) (huv : u < v) (hv : v < T)
    (havg : (∫ t in u..v, ∫ x, metricScalarAt (S.base.metric t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ (v - u) * η) :
    IsAlmostStatic S K T η 1 p := by
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hstart : a < splittingStart T η 1 := by
    have : 0 < (Module.finrank ℝ E : ℝ) / (2 * η) := div_pos hnpos (by linarith [hη.1])
    linarith
  have horder := splitting_time_order (T := T) hη.1 hη.2 zero_lt_one
  have hcarrier : Icc (splittingStart T η 1) T ⊆ J.carrier :=
    fun _ ht => hslab ⟨hstart.trans_le ht.1, ht.2⟩
  apply isAlmostStatic_unit_of_scalar_bounds S hS hK hg hflow hstart.le le_rfl hcarrier hη p
  · intro t ht x
    have hat := hstart.trans_le ht.1
    have htT := ht.2.trans horder.2.le
    have hR := scalar_lower_bound_from_finite_past S hS hat
      (fun _ hz => hslab ⟨hz.1, hz.2.trans htT⟩)
      (fun _ hz => hflow ⟨hz.1, hz.2.trans_le htT⟩) x
    have hta : (Module.finrank ℝ E : ℝ) / (2 * η) ≤ t - a :=
      hpast.trans (sub_le_sub_right ht.1 a)
    have hmul := (div_le_iff₀ (by linarith [hη.1] : (0 : ℝ) < 2 * η)).mp hta
    have hq : (Module.finrank ℝ E : ℝ) / (2 * (t - a)) ≤ η :=
      (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (t - a))).mpr (by linarith)
    rw [neg_div] at hR
    exact le_trans (by linarith) hR
  · let m := fun t => ∫ x, metricScalarAt (S.base.metric t) x
                          ∂conjugateKernelMeasure S.base.metric K T p t
    have hau := (hstart.trans horder.1).trans_le hu
    have hR : ContinuousOn (fun z : ℝ × M => metricScalarAt (S.base.metric z.1) z.2)
        (Icc u v ×ˢ univ) :=
      hS.scalarCont.mono (prod_mono (fun _ ht => hslab ⟨hau.trans_le ht.1, ht.2.trans hv.le⟩)
        Subset.rfl)
    have hm : ContinuousOn m (Icc u v) :=
      hK.continuousOn_conjugate_moving_integral hg (hau.trans (huv.trans hv)) le_rfl p
        (fun _ ht => ⟨hau.le.trans ht.1, ht.2.trans hv.le⟩) _ hR
    have hi : IntervalIntegrable m volume u v :=
      (show ContinuousOn m (uIcc u v) by simpa only [uIcc_of_le huv.le] using hm).intervalIntegrable
    have hh := intervalIntegral.integral_mono_on (μ := volume) huv.le
      (intervalIntegrable_const (c := m (splittingEnd T η 1))) hi
      (fun t ht => integral_conjugate_scalar_mono S hS hflow hg hK
        (hstart.trans horder.1).le (hu.trans ht.1) (ht.2.trans hv.le) le_rfl
        (fun _ hz => hslab ⟨(hstart.trans horder.1).trans_le hz.1,
          hz.2.trans (ht.2.trans hv.le)⟩) p)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact (mul_le_mul_iff_right₀ (sub_pos.mpr huv)).mp (hh.trans havg)

end Generic

/-! ## Bad rows -/

section Rows
variable {n : ℕ} {Y : ℝ}

/-- The pole time lies strictly after the start of the splitting window. -/
theorem CodimTwoBadRow.start_lt (Z : CodimTwoBadRow.{u} n Y) :
    splittingStart Z.T Z.tolerance 1 < Z.T :=
  (splitting_time_order Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos).1.trans
    (splitting_time_order Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos).2

theorem CodimTwoBadRow.isSolutionOn (Z : CodimTwoBadRow.{u} n Y) : IsSolutionOn Z.S :=
  Z.flow.isSolutionOn_of_ordConnected Z.interval Z.start_lt Z.window

theorem CodimTwoBadRow.heatKernel (Z : CodimTwoBadRow.{u} n Y) :
    IsEvolvingHeatKernel Z.S.base.metric (splittingStart Z.T Z.tolerance 1) Z.T Z.K :=
  Z.kernel _ _ Z.start_lt Z.window

theorem CodimTwoBadRow.locallySmooth (Z : CodimTwoBadRow.{u} n Y) :
    MetricFamilyLocallySmoothOn Z.S.base.metric (splittingStart Z.T Z.tolerance 1) Z.T :=
  metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension Z.window

theorem CodimTwoBadRow.regularSlab (Z : CodimTwoBadRow.{u} n Y) :
    Ioo (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.regular :=
  ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans Z.window)).trans Z.regular

theorem CodimTwoBadRow.slab (Z : CodimTwoBadRow.{u} n Y) :
    Ioc (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.carrier :=
  Ioc_subset_Icc_self.trans Z.window

theorem CodimTwoBadRow.start_le_sub_one (Z : CodimTwoBadRow.{u} n Y) :
    splittingStart Z.T Z.tolerance 1 ≤ Z.T - 1 := by
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ Z.tolerance_mem.1).mpr Z.tolerance_mem.2.le
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- **The Ricci energy bound** (the use of `Prop_improved_L2`, line 5907), for
`2 ≤ n`: `∫_{T-2θ}^{T-θ} ∫ |Ric|² dν dt ≤ (n/(2θ) + n)/2` on every bad row. The
scalar lower bound `R ≥ -n` at `T - 2θ` comes from the past of length at least
`1/2`. -/
theorem CodimTwoBadRow.ricciEnergy_le (hn : 2 ≤ n) (Z : CodimTwoBadRow.{u} n Y)
    {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4)) :
    IntegrableOn (fun t => ∫ x,
        normSq0S (Z.S.base.metric t) x 2 (metricRicciAt (Z.S.base.metric t) x)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t)
        (Icc (Z.T - 2 * θ) (Z.T - θ)) ∧
      (∫ t in (Z.T - 2 * θ)..(Z.T - θ), ∫ x,
        normSq0S (Z.S.base.metric t) x 2 (metricRicciAt (Z.S.base.metric t) x)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t) ≤
        ((n : ℝ) / (2 * θ) + n) / 2 := by
  have : NeZero n := ⟨by omega⟩
  let : Nonempty Z.M := ⟨Z.p⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  let a := splittingStart Z.T Z.tolerance 1
  have ha1 : a ≤ Z.T - 1 := Z.start_le_sub_one
  have hs : a < Z.T - 2 * θ := by linarith [hθ.2]
  have hR (x : Z.M) : -(n : ℝ) ≤ metricScalarAt (Z.S.base.metric (Z.T - 2 * θ)) x := by
    have hT2 : Z.T - 2 * θ ≤ Z.T := by linarith [hθ.1]
    have hh := scalar_lower_bound_from_finite_past Z.S Z.isSolutionOn hs
      (fun _ hz => Z.slab ⟨hz.1, hz.2.trans hT2⟩)
      (fun _ hz => Z.regularSlab ⟨hz.1, hz.2.trans_le hT2⟩) x
    rw [finrank_euclideanSpace_fin, neg_div] at hh
    have hd : 1 ≤ 2 * (Z.T - 2 * θ - a) := by linarith [hθ.2]
    have hq : (n : ℝ) / (2 * (Z.T - 2 * θ - a)) ≤ n :=
      div_le_self (Nat.cast_nonneg n) hd
    exact le_trans (by linarith) hh
  have hh := conjugate_ricci_energy_integrable_and_le_of_initial_scalar_lower Z.S
    (s := Z.T - 2 * θ) (d := Z.T - θ) Z.isSolutionOn Z.heatKernel
    Z.locallySmooth Z.regularSlab Z.window hs.le
    (by linarith [hθ.1]) (by linarith [hθ.1]) le_rfl
    (by rw [finrank_euclideanSpace_fin]; omega) Z.p hR
  simp only [finrank_euclideanSpace_fin, sub_neg_eq_add] at hh
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  congr 3
  ring

/-- One bad row with small tolerance and small later scalar average is almost
static at `δ`, for `2 ≤ n`. -/
theorem CodimTwoBadRow.isAlmostStatic_of_scalar_average (hn : 2 ≤ n)
    (Z : CodimTwoBadRow.{u} n Y) {δ θ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (hθδ : 2 * θ ≤ δ)
    (htol : Z.tolerance < ((n : ℝ) / (2 * δ) + δ⁻¹ + 1)⁻¹)
    (havg : (∫ t in (Z.T - 2 * θ)..(Z.T - θ), ∫ x, metricScalarAt (Z.S.base.metric t) x
      ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t) ≤ θ * δ) :
    IsAlmostStatic Z.S Z.K Z.T δ 1 Z.p := by
  have : NeZero n := ⟨by omega⟩
  let : Nonempty Z.M := ⟨Z.p⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  have htinv : (n : ℝ) / (2 * δ) + δ⁻¹ + 1 < Z.tolerance⁻¹ := by
    have h := inv_strictAnti₀ Z.tolerance_mem.1 htol
    rwa [inv_inv] at h
  apply almostStatic_of_later_scalar_integral Z.S (u := Z.T - 2 * θ) (v := Z.T - θ)
    Z.isSolutionOn Z.p Z.heatKernel
    Z.locallySmooth Z.regularSlab Z.slab hδ
  · rw [finrank_euclideanSpace_fin]
    simp only [splittingStart, one_pow, mul_one]
    linarith
  · simp only [splittingEnd, one_pow, mul_one]
    linarith
  · linarith
  · linarith
  · exact havg.trans_eq (by ring)

end Rows

/-! ## Diagonal choice -/

/-- If a property holds eventually at each tolerance `1/(k+2)`, then it holds
eventually along a tolerance sequence tending to zero. -/
theorem exists_tendsto_zero_eventually_of_forall {P : ℝ → ℕ → Prop}
    (h : ∀ k : ℕ, ∀ᶠ i in atTop, P (1 / ((k : ℝ) + 2)) i) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ i in atTop, P (δ i) i := by
  choose N hN using fun k => eventually_atTop.mp (h k)
  let m : ℕ → ℕ := fun i => Nat.findGreatest (fun k => N k ≤ i) i
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun K => eventually_atTop.2 ⟨max K (N K), fun i hi => ?_⟩
    exact Nat.le_findGreatest ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)
  refine ⟨fun i => 1 / ((m i : ℝ) + 2), ?_, ?_⟩
  · have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h2.comp hm
  · refine eventually_atTop.2 ⟨N 0, fun i hi => hN _ _ ?_⟩
    exact Nat.findGreatest_spec (P := fun k => N k ≤ i) (Nat.zero_le i) hi

/-! ## Assembly -/

/-- **`Cl_eps_static` (line 5900) over the limit-step child.** The Ricci energy
bound, the scalar lower bound from the long window, the monotone scalar means
`d/dt ∫ R dν = 2 ∫ |Ric|² dν`, and the diagonal choice of `δᵢ → 0` are proved.
For `n ≤ 1` there are no bad rows, since `r_Rm = ∞`. -/
theorem codimTwoAlmostStatic_of_children {n : ℕ}
    (hFlat : CodimTwoFlatLimitScalarStatement.{u} n) :
    CodimTwoAlmostStaticStatement.{u} n := by
  intro Y X hlim
  by_cases hn : n ≤ 1
  · exfalso
    have hbad := (X 0).bad
    rw [curvatureRadius_eq_top_of_finrank_le_one (X 0).S
      (by rw [finrank_euclideanSpace_fin]; exact hn)] at hbad
    exact not_top_lt hbad
  have hn2 : 2 ≤ n := by omega
  apply exists_tendsto_zero_eventually_of_forall
    (P := fun δ i => IsAlmostStatic (X i).S (X i).K (X i).T δ 1 (X i).p)
  intro k
  set δ : ℝ := 1 / ((k : ℝ) + 2) with hδdef
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [hδdef, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set θ : ℝ := δ / 4 with hθdef
  have hθ : θ ∈ Ioc (0 : ℝ) (1 / 4) := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hc : 0 < ((n : ℝ) / (2 * δ) + δ⁻¹ + 1)⁻¹ := by
    have : 0 < δ := hδ.1
    positivity
  filter_upwards [hFlat Y X hlim θ hθ (((n : ℝ) / (2 * θ) + n) / 2)
      (fun i => (X i).ricciEnergy_le hn2 hθ) (θ * δ) (mul_pos hθ.1 hδ.1),
    hlim.eventually_lt_const hc] with i havg htol
  exact (X i).isAlmostStatic_of_scalar_average hn2 hδ hθ.1 (by linarith [hδ.1]) htol havg

end RicciFlow.Bamler.Structure
