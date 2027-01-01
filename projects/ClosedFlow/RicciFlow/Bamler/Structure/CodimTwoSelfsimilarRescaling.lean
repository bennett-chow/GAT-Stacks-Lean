/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoStaticCone
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularity
import RicciFlow.Bamler.Structure.AlmostStaticUnitRescaling
import RicciFlow.Bamler.Structure.SplittingStaticRadiusRestriction
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Bamler.Structure.SelfsimilarGoodScale
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Regularity.LowDimensionalRadius

/-! # Selfsimilar rescaling of codimension-two bad rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_2` (line 5886, via `Prop_NN_almost_constant_selfsimilar`).
This file proves the child `CodimTwoSelfsimilarRescalingStatement` of
`CodimTwoStaticCone.lean`.

For a target tolerance `η`, the bad-scale count
(`exists_selfsimilar_scale_in_uniform_interval`, ratio `1/2`) gives a radius
`ρ ∈ [L(η), 1]`, `L(η) = 2^{-B(n, Y, η)}`, at which the row is
`(η, ρ)`-selfsimilar. When the tolerance and the staticity parameter are at most
`η L(η)²`, strong splitting and staticity restrict to `(η, ρ)`
(`IsStrongSplittingMap.restrict_radius`, `IsAlmostStatic.restrict_radius`), the
Nash entropy at `ρ²` is at least the one at `1` (monotonicity), and
`r_Rm / ρ < tolerance / ρ ≤ η`. Parabolic rescaling by `ρ⁻²` about the pole
gives a bad row at tolerance `η` that is `(η, 1)`-static and `(η, 1)`-selfsimilar.
A diagonal choice `ηᵢ → 0` slow enough for the given tolerances finishes the
proof.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The diagonal choice of tolerances -/

/-- For any positive budget `φ` on `(0, 1)` and any null sequence `a`, some
tolerances `ηᵢ ∈ (0, 1)` tend to zero slowly enough that eventually
`aᵢ ≤ φ(ηᵢ)`. -/
theorem exists_slow_tolerance_sequence (φ : ℝ → ℝ) (hφ : ∀ η ∈ Ioo (0 : ℝ) 1, 0 < φ η)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, (∀ i, η i ∈ Ioo (0 : ℝ) 1) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, a i ≤ φ (η i) := by
  classical
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hmem (k : ℕ) : e k ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  let k : ℕ → ℕ := fun i => Nat.findGreatest (fun j => a i ≤ φ (e j)) i
  have hev (j : ℕ) : ∀ᶠ i in atTop, a i ≤ φ (e j) :=
    (ha.eventually (gt_mem_nhds (hφ _ (hmem j)))).mono fun _ h => h.le
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    filter_upwards [hev K, eventually_ge_atTop K] with i hi hiK
    exact Nat.le_findGreatest hiK hi
  refine ⟨fun i => e (k i), fun i => hmem _, he.comp hk, ?_⟩
  filter_upwards [hev 0] with i hi
  exact Nat.findGreatest_spec (P := fun j => a i ≤ φ (e j)) (Nat.zero_le i) hi

/-! ## One row -/

/-- The uniform lower bound `2^{-B(n, Y, η)}` of the selfsimilar radius. -/
def codimTwoScaleFloor (n : ℕ) (Y η : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ selfsimilarBadScaleBound n Y η (1 / 2)

theorem codimTwoScaleFloor_pos (n : ℕ) (Y η : ℝ) : 0 < codimTwoScaleFloor n Y η := by
  unfold codimTwoScaleFloor
  positivity

/-- One bad row whose tolerance and staticity parameter are at most
`η L(η)²` rescales to a bad row at tolerance `η` that is `(η, 1)`-static and
`(η, 1)`-selfsimilar. -/
theorem CodimTwoBadRow.exists_selfsimilar_rescaling {n : ℕ} {Y : ℝ}
    (X : CodimTwoBadRow.{u} n Y) {δ η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hst : IsAlmostStatic X.S X.K X.T δ 1 X.p)
    (htol : X.tolerance ≤ η * codimTwoScaleFloor n Y η ^ 2)
    (hδ : δ ≤ η * codimTwoScaleFloor n Y η ^ 2) :
    ∃ X' : CodimTwoBadRow.{u} n Y, X'.tolerance = η ∧
      IsAlmostStatic X'.S X'.K X'.T η 1 X'.p ∧
      IsAlmostSelfsimilar X'.S X'.K X'.T η 1 X'.p := by
  have hn : 2 ≤ n := by
    by_contra hlow
    have htop := curvatureRadius_eq_top_of_finrank_le_one X.S
      (by rw [finrank_euclideanSpace_fin]; omega) X.p X.T
    exact (lt_top_iff_ne_top.mp (X.bad.trans ENNReal.ofReal_lt_top)) htop
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hε := X.tolerance_mem
  -- the unit slab `[T - 1, T]`
  have hat : splittingStart X.T X.tolerance 1 < X.T :=
    (splitting_time_order hε.1 hε.2 one_pos).1.trans (splitting_time_order hε.1 hε.2 one_pos).2
  have hS : IsSolutionOn X.S := X.flow.isSolutionOn_of_ordConnected X.interval hat X.window
  have hstart : splittingStart X.T X.tolerance 1 ≤ X.T - 1 := by
    have h1 : 1 ≤ X.tolerance⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hslab : Icc (X.T - 1) X.T ⊆ X.D.carrier :=
    (Icc_subset_Icc hstart le_rfl).trans X.window
  have hlt : X.T - 1 < X.T := by linarith
  have hK1 := X.kernel (X.T - 1) X.T hlt hslab
  have hg1 : MetricFamilyLocallySmoothOn X.S.base.metric (X.T - 1) X.T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn X.flow.metric_local_extension hslab
  have hreg1 : Ioo (X.T - 1) X.T ⊆ X.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans X.regular
  have hanchor : -Y ≤ pointedNashEntropy X.S.base.metric X.K (X.T - 1 ^ 2) X.T X.p := by
    rw [one_pow]
    exact X.entropy
  -- the selfsimilar radius
  obtain ⟨ρ, hρ, hss⟩ := exists_selfsimilar_scale_in_uniform_interval X.S hS hK1 hg1 le_rfl
    hreg1 hslab (by rw [one_pow]) hη one_pos (σ := 1 / 2) ⟨by norm_num, by norm_num⟩ X.p hanchor
  rw [hfin, mul_one] at hρ
  have hL := codimTwoScaleFloor_pos n Y η
  have hLρ : codimTwoScaleFloor n Y η ≤ ρ := hρ.1
  have hρpos : 0 < ρ := hL.trans_le hLρ
  have hρ1 : ρ ≤ 1 := hρ.2
  have hbudget : η * codimTwoScaleFloor n Y η ^ 2 ≤ η * ρ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLρ 2) hη.1.le
  have hbε : X.tolerance * 1 ^ 2 ≤ η * ρ ^ 2 := by rw [one_pow, mul_one]; linarith
  have hbδ : δ * 1 ^ 2 ≤ η * ρ ^ 2 := by rw [one_pow, mul_one]; linarith
  have hst' : IsAlmostStatic X.S X.K X.T η ρ X.p :=
    hst.restrict_radius hρpos hρ1 hbδ hη.2
  -- the parabolic rescaling by `ρ⁻²` about the pole
  let c : ℝ := ρ⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hρpos) 2
  have hTD : X.T ∈ X.D.carrier := hslab ⟨hlt.le, le_rfl⟩
  have hsqrt : Real.sqrt c * ρ = 1 := by
    rw [Real.sqrt_sq (inv_nonneg.mpr hρpos.le), inv_mul_cancel₀ hρpos.ne']
  have hcρ : c * ρ ^ 2 = 1 := by
    simp only [c]
    rw [← mul_pow, inv_mul_cancel₀ hρpos.ne', one_pow]
  have h0 : c * (X.T - X.T) = 0 := by ring
  have h1 : c * (X.T - ρ ^ 2 - X.T) = 0 - 1 := by linear_combination -hcρ
  let Shat := parabolicSolution X.S X.T c hc hTD
  let Khat := rescaledKernel (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) X.K c X.T
  have hKhat : IsEvolvingHeatKernelOn Shat.base.metric (parabolicInterval X.D X.T c hTD).carrier
      Khat :=
    X.kernel.parabolic_rescale X.flow.metric_local_extension c hc X.T
  have hflowhat : RicciFlow.Geometry.Flow.IsRicciFlowOn Shat.base.metric
      (parabolicInterval X.D X.T c hTD).carrier :=
    X.flow.parabolic c hc X.T
  have hwinhat : Icc (splittingStart 0 η 1) 0 ⊆ (parabolicInterval X.D X.T c hTD).carrier := by
    apply parabolicInterval_Icc_subset_carrier X.T c hc hTD
    have hs : X.T + splittingStart 0 η 1 / c = splittingStart X.T η ρ := by
      simp only [splittingStart, c, one_pow, mul_one, zero_sub, inv_pow, div_inv_eq_mul]
      ring
    rw [hs, zero_div, add_zero]
    exact hst'.time_domain
  -- entropy: `𝒩(ρ²) ≥ 𝒩(1) ≥ -Y`
  have hmono : pointedNashEntropy X.S.base.metric X.K (X.T - 1) X.T X.p ≤
      pointedNashEntropy X.S.base.metric X.K (X.T - ρ ^ 2) X.T X.p := by
    have hanti := pointedNashEntropy_antitoneOn_scale X.S hS hK1 hg1 le_rfl hreg1 hslab
      (by omega) X.p
    have hm1 : (1 : ℝ) ∈ Ioc 0 (X.T - (X.T - 1)) := ⟨one_pos, by linarith⟩
    have hmρ : ρ ^ 2 ∈ Ioc 0 (X.T - (X.T - 1)) :=
      ⟨pow_pos hρpos 2, by nlinarith⟩
    exact hanti hmρ hm1 (by nlinarith)
  have hentropy : pointedNashEntropy Shat.base.metric Khat (0 - 1) 0 X.p =
      pointedNashEntropy X.S.base.metric X.K (X.T - ρ ^ 2) X.T X.p := by
    have h := pointedNashEntropy_parabolic_rescale (s := X.T - ρ ^ 2) (t := X.T) hK1
      (by nlinarith) (by nlinarith [pow_pos hρpos 2]) le_rfl c hc X.T X.p
    rw [h0, h1] at h
    exact h
  -- strong splitting at `(η, ρ)`, rescaled
  have hsplithat : IsStronglySplit Shat.base.metric Khat 0 η 1 X.p ((n : ℤ) - 1) := by
    obtain ⟨y, hy⟩ := X.split
    have h := IsStronglySplit.rescaled ⟨y, hy.restrict_radius hε.1 hρpos hρ1 hbε⟩ hc X.T hη
      hρpos
    rw [h0, hsqrt] at h
    exact h
  -- the bad radius
  have hbadhat : curvatureRadius Shat X.p 0 < ENNReal.ofReal η := by
    have hradius : curvatureRadius Shat X.p 0 =
        ENNReal.ofReal (Real.sqrt c) * curvatureRadius X.S X.p X.T := by
      rw [curvatureRadius_parabolicSolution]
      simp only [parabolicTime, zero_div, add_zero]
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hsc' : Real.sqrt c = ρ⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hρpos.le)
    have hle : Real.sqrt c * X.tolerance ≤ η := by
      rw [hsc', inv_mul_le_iff₀ hρpos]
      nlinarith [mul_nonneg (mul_nonneg hη.1.le hρpos.le) (sub_nonneg.mpr hρ1)]
    rw [hradius, mul_comm]
    calc curvatureRadius X.S X.p X.T * ENNReal.ofReal (Real.sqrt c) <
          ENNReal.ofReal X.tolerance * ENNReal.ofReal (Real.sqrt c) :=
          ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hsc).ne' ENNReal.ofReal_ne_top X.bad
      _ = ENNReal.ofReal (X.tolerance * Real.sqrt c) := (ENNReal.ofReal_mul hε.1.le).symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hle)
  let X' : CodimTwoBadRow.{u} n Y :=
    { M := X.M
      D := parabolicInterval X.D X.T c hTD
      S := Shat
      interval := parabolicInterval_ordConnected X.interval X.T c hc hTD
      regular := parabolicInterval_interior_subset_regular X.regular X.T c hc hTD
      flow := hflowhat
      K := Khat
      kernel := hKhat
      p := X.p
      T := 0
      tolerance := η
      tolerance_mem := hη
      window := hwinhat
      entropy := by rw [hentropy]; exact X.entropy.trans hmono
      split := hsplithat
      bad := hbadhat }
  refine ⟨X', rfl, ?_, ?_⟩
  · have h := hst'.rescaled_unit_of_radius_le_one hρ1 X.T hTD
    rw [h0] at h
    exact h
  · have hKss := X.kernel (splittingStart X.T η ρ) X.T
      (lt_of_lt_of_le (splitting_time_order hη.1 hη.2 hρpos).1
        (splitting_time_order hη.1 hη.2 hρpos).2.le) hss.time_domain
    have h := hss.rescaled hKss le_rfl le_rfl hc X.T hTD
    rw [h0, hsqrt] at h
    exact h

/-! ## The child -/

/-- **Child `CodimTwoSelfsimilarRescalingStatement` filled** (line 5886). -/
theorem codimTwoSelfsimilarRescaling (n : ℕ) : CodimTwoSelfsimilarRescalingStatement.{u} n := by
  intro Y X δ htol hδ hst
  let φ : ℝ → ℝ := fun η => η * codimTwoScaleFloor n Y η ^ 2
  have hφ : ∀ η ∈ Ioo (0 : ℝ) 1, 0 < φ η := fun η hη =>
    mul_pos hη.1 (pow_pos (codimTwoScaleFloor_pos n Y η) 2)
  have ha : Tendsto (fun i => max (X i).tolerance (δ i)) atTop (𝓝 0) := by
    simpa only [max_self] using htol.max hδ
  obtain ⟨η, hη, hηlim, hηev⟩ := exists_slow_tolerance_sequence φ hφ ha
  have hrow (i : ℕ) : ∃ X' : CodimTwoBadRow.{u} n Y,
      (IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p ∧
        max (X i).tolerance (δ i) ≤ φ (η i)) →
      X'.tolerance = η i ∧ IsAlmostStatic X'.S X'.K X'.T (η i) 1 X'.p ∧
        IsAlmostSelfsimilar X'.S X'.K X'.T (η i) 1 X'.p := by
    by_cases h : IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p ∧
        max (X i).tolerance (δ i) ≤ φ (η i)
    · obtain ⟨X', hX'⟩ := (X i).exists_selfsimilar_rescaling (hη i) h.1
        ((le_max_left _ _).trans h.2) ((le_max_right _ _).trans h.2)
      exact ⟨X', fun _ => hX'⟩
    · exact ⟨X i, fun h' => absurd h' h⟩
  choose X' hX' using hrow
  have hev : ∀ᶠ i in atTop, (X' i).tolerance = η i ∧
      IsAlmostStatic (X' i).S (X' i).K (X' i).T (η i) 1 (X' i).p ∧
      IsAlmostSelfsimilar (X' i).S (X' i).K (X' i).T (η i) 1 (X' i).p :=
    (hst.and hηev).mono fun i hi => hX' i hi
  refine ⟨X', η, ?_, hηlim, hev.mono fun _ h => h.2.1, hev.mono fun _ h => h.2.2⟩
  exact hηlim.congr' (hev.mono fun _ h => h.1.symm)

end RicciFlow.Bamler.Structure
