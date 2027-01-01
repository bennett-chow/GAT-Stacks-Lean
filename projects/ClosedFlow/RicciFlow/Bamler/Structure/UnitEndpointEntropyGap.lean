/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitRegularSlab
import RicciFlow.Bamler.Entropy.NashFixedEarlierContinuity
import DifferentialGeometry.Geometry.Comparison.DistanceFamily
import Mathlib.Analysis.Convex.Topology

/-! # Endpoint witnesses for the literal almost-static source profile

All distances and curvature witnesses use the original full solution. This
module supplies the continuity and interior approximation used to move a bad
two-sided cylinder test into a genuine regular source slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual Riemann norm on the original source. -/
def ClosedUnitRicciSource.riemannNorm (X : ClosedUnitRicciSource.{u} E)
    (t : ℝ) (y : X.data.M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric t) y 4
    (metricRm04At (X.data.S.base.metric t) y))

/-- Failure of the actual radius bound has a genuine spacetime witness,
including when its evaluated time is a carrier endpoint after the pole. -/
theorem ClosedUnitRicciSource.radius_failure_witness
    {X : ClosedUnitRicciSource.{u} E} {η : ℝ} (hη : 0 < η)
    (hbad : X.radius < ENNReal.ofReal η) :
    ∃ s ∈ X.domain.carrier, |s - X.time| ≤ η ^ 2 ∧
      ∃ y ∈ riemannianBallOf (X.data.S.base.metric X.time) X.data.basepoint η,
        (η⁻¹) ^ 2 < X.riemannNorm s y := by
  classical
  have hnot : ¬ IsCurvatureRadius X.data.S X.data.basepoint X.time η := by
    intro h
    exact (not_le_of_gt hbad) h.le_radius
  by_contra hnone
  apply hnot
  refine ⟨hη, ?_⟩
  intro s hs htime y hy
  have hle : X.riemannNorm s y ≤ (η⁻¹) ^ 2 :=
    le_of_not_gt fun h => hnone ⟨s, hs, htime, y, hy, h⟩
  simpa only [ClosedUnitRicciSource.riemannNorm, SolutionFamily.rm04,
    metricRm04_apply] using hle

/-- Original pole-time distance is continuous through both carrier faces.
Compactness supplies completeness; no global Ricci bound is imposed. -/
theorem ClosedUnitRicciSource.pole_distance_continuous
    (X : ClosedUnitRicciSource.{u} E) (y : X.data.M) :
    ContinuousOn (fun t => riemannianEDistOf (X.data.S.base.metric t) X.data.basepoint y)
      X.domain.carrier := by
  have h := DifferentialGeometry.Geometry.Riemannian.continuousOn_riemannianEDistOf
    X.data.S.base.metric X.interval X.data.isSolution.smoothMetric.metricTensor_cont
    (fun _ _ => RiemannianMetricComplete.of_compact _) X.data.basepoint
  exact h.comp (f := fun t => (t, y))
    (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)

private def interiorSequence (m x : ℝ) (i : ℕ) : ℝ :=
  (1 - 1 / ((i : ℝ) + 2)) * x + (1 / ((i : ℝ) + 2)) * m

private theorem interiorSequence_mem_and_tendsto
    {J : Set ℝ} (hJ : OrdConnected J) {m x : ℝ}
    (hm : m ∈ interior J) (hx : x ∈ J) :
    (∀ i, interiorSequence m x i ∈ interior J) ∧
      Tendsto (interiorSequence m x) atTop (𝓝 x) := by
  have hcpos (i : ℕ) : 0 < 1 / ((i : ℝ) + 2) := by positivity
  have hcone (i : ℕ) : 1 / ((i : ℝ) + 2) ≤ 1 :=
    (div_le_one₀ (by positivity : 0 < (i : ℝ) + 2)).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) i])
  have hclim : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine ⟨?_, ?_⟩
  · intro i
    simpa only [interiorSequence, smul_eq_mul] using
      hJ.convex.combo_self_interior_mem_interior hx hm
        (sub_nonneg.mpr (hcone i)) (hcpos i) (by ring)
  · change Tendsto (fun i : ℕ => (1 - 1 / ((i : ℝ) + 2)) * x +
        (1 / ((i : ℝ) + 2)) * m) atTop (𝓝 x)
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hclim).mul
        (tendsto_const_nhds (x := x))).add (hclim.mul (tendsto_const_nhds (x := m)))

set_option maxHeartbeats 2000000 in
-- Several endpoint continuity statements are composed on the packed actual source.
private theorem exists_regular_bad_test
    {X : ClosedUnitRicciSource.{u} E} {η ε : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hsmall : 2 * η < ε)
    (hstatic : X.almostStatic η) (ha : X.kernelStart ≤ X.time - 1)
    (hbad : X.radius < ENNReal.ofReal η) (hN : -ε / 2 ≤ X.entropy) :
    ∃ τ r s : ℝ, ∃ y : X.data.M,
      0 < r ∧ τ ≤ X.time ∧ τ - r ^ 2 = X.time - 1 ∧ 2 * η < ε * r ∧
      -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel
        (X.time - 1) τ X.data.basepoint ∧
      Icc (X.time - 1) (max τ s) ⊆ X.domain.regular ∧ X.time - 1 ≤ s ∧
      |s - τ| ≤ (2 * η) ^ 2 ∧
      y ∈ riemannianBallOf (X.data.S.base.metric τ) X.data.basepoint (2 * η) ∧
      ((2 * η)⁻¹) ^ 2 < X.riemannNorm s y := by
  obtain ⟨s, hs, htime, y, hy, hRm⟩ := X.radius_failure_witness hη hbad
  let a := X.time - 1
  let c := X.time - 1 / 2
  let t : ℕ → ℝ := fun i => X.time - 1 / ((i : ℝ) + 2)
  have hband : Icc a X.time ⊆ X.domain.carrier := ClosedUnitRicciSource.unit_slab hstatic
  have hopen : Ioo a X.time ⊆ interior X.domain.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hband)
  have hapos : a < c := by dsimp [a, c]; linarith
  have hcT : c < X.time := by dsimp [c]; linarith
  have hc : c ∈ interior X.domain.carrier := hopen ⟨hapos, hcT⟩
  have hat : a ∈ interior X.domain.carrier := by
    have hi : 1 < η⁻¹ := (one_lt_inv₀ hstatic.epsilon_pos).mpr hstatic.epsilon_lt_one
    have hh : splittingStart X.time η 1 < a := by
      simp only [splittingStart, one_pow, mul_one]; dsimp [a]; linarith only [hi]
    exact ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans hstatic.time_domain)) ⟨hh, by dsimp [a]; linarith⟩
  have hcoeff (i : ℕ) : 0 < 1 / ((i : ℝ) + 2) ∧ 1 / ((i : ℝ) + 2) ≤ 1 / 2 := by
    refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have htband (i : ℕ) : t i ∈ Icc c X.time := by
    have h := hcoeff i
    dsimp [t, c]
    constructor <;> linarith
  have htopen (i : ℕ) : t i ∈ Ioo a X.time := by
    have h := hcoeff i
    dsimp [t, a]
    constructor <;> linarith
  have htlim : Tendsto t atTop (𝓝 X.time) := by
    have hlim : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [t, sub_zero] using (tendsto_const_nhds (x := X.time)).sub hlim
  have htwithin : Tendsto t atTop (𝓝[Icc c X.time] X.time) :=
    tendsto_nhdsWithin_iff.mpr ⟨htlim, Eventually.of_forall htband⟩
  have hNlim : Tendsto (fun i => pointedNashEntropy X.data.S.base.metric X.kernel
      a (t i) X.data.basepoint) atTop (𝓝 X.entropy) := by
    have hh : Tendsto (fun τ => pointedNashEntropy X.data.S.base.metric X.kernel
        a τ X.data.basepoint) (𝓝[Icc c X.time] X.time) (𝓝 X.entropy) :=
      pointedNashEntropy_continuousOn_fixed_earlier_time X.isKernel ha hapos
        X.data.basepoint X.time ⟨hcT.le, le_rfl⟩
    exact hh.comp htwithin
  have hrlim : Tendsto (fun i => ε * Real.sqrt (t i - a)) atTop (𝓝 ε) := by
    have hgap : X.time - a = 1 := by dsimp [a]; ring
    simpa only [hgap, Real.sqrt_one, mul_one] using
      (tendsto_const_nhds (x := ε)).mul ((htlim.sub (tendsto_const_nhds (x := a))).sqrt)
  have hDlim : Tendsto (fun i => riemannianEDistOf (X.data.S.base.metric (t i))
      X.data.basepoint y) atTop
      (𝓝 (riemannianEDistOf (X.data.S.base.metric X.time) X.data.basepoint y)) := by
    have hh : Tendsto (fun τ => riemannianEDistOf (X.data.S.base.metric τ)
        X.data.basepoint y) (𝓝[X.domain.carrier] X.time)
        (𝓝 (riemannianEDistOf (X.data.S.base.metric X.time) X.data.basepoint y)) :=
      X.pole_distance_continuous y X.time (hband ⟨by dsimp [a]; linarith, le_rfl⟩)
    exact hh.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htlim, Eventually.of_forall fun i =>
        hband ⟨(htopen i).1.le, (htopen i).2.le⟩⟩)
  have hD : riemannianEDistOf (X.data.S.base.metric X.time) X.data.basepoint y <
      ENNReal.ofReal (2 * η) :=
    hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have htime' : |s - X.time| < (2 * η) ^ 2 :=
    htime.trans_lt (by nlinarith only [sq_pos_of_pos hη])
  have hs0 : a < s := by
    have hh := (abs_le.mp htime).1
    have hlt : η ^ 2 < 1 := by
      simpa only [one_pow] using
        (sq_lt_sq₀ hη.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hstatic.epsilon_lt_one
    dsimp [a]
    linarith only [hh, hlt]
  have hne : ∀ᶠ i in atTop, -ε < pointedNashEntropy X.data.S.base.metric X.kernel
      a (t i) X.data.basepoint := hNlim.eventually_const_lt (by linarith only [hN, hε])
  obtain ⟨i, hNi, hri, hdi, hti⟩ :=
    (hne.and ((hrlim.eventually_const_lt hsmall).and
      ((hDlim.eventually_lt_const hD).and
        (((tendsto_const_nhds (x := s)).sub htlim).abs.eventually_lt_const htime')))).exists
  let q := interiorSequence c s
  obtain ⟨hqmem, hqlim⟩ := interiorSequence_mem_and_tendsto X.interval hc hs
  have hqwithin : Tendsto q atTop (𝓝[X.domain.carrier] s) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hqlim, Eventually.of_forall fun j => interior_subset (hqmem j)⟩
  have hF : Tendsto (fun j => X.riemannNorm (q j) y) atTop (𝓝 (X.riemannNorm s y)) := by
    have hh : Tendsto (fun τ => Real.sqrt (Tensor0SBundle.normSq0S
        (X.data.S.base.metric τ) y 4 (X.data.S.base.rm04 τ y)))
        (𝓝[X.domain.carrier] s)
        (𝓝 (Real.sqrt (Tensor0SBundle.normSq0S
          (X.data.S.base.metric s) y 4 (X.data.S.base.rm04 s y)))) :=
      X.data.isSolution.continuousOn_riemannNorm_time y s hs
    simpa only [Function.comp_def, ClosedUnitRicciSource.riemannNorm,
      SolutionFamily.rm04, metricRm04_apply] using hh.comp hqwithin
  have hinv : (2 * η)⁻¹ < η⁻¹ :=
    (inv_lt_inv₀ (by positivity) hη).mpr (by linarith)
  have hsq : ((2 * η)⁻¹) ^ 2 < (η⁻¹) ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr hinv
  obtain ⟨j, hqj, hFj, htj⟩ :=
    ((hqlim.eventually_const_lt hs0).and
      ((hF.eventually_const_lt (hsq.trans hRm)).and
        ((hqlim.sub (tendsto_const_nhds (x := t i))).abs.eventually_lt_const hti))).exists
  let r := Real.sqrt (t i - a)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr (htopen i).1)
  have hrtime : t i - r ^ 2 = a := by
    dsimp only [r]
    rw [Real.sq_sqrt (sub_nonneg.mpr (htopen i).1.le)]
    ring
  have hmax : max (t i) (q j) ∈ interior X.domain.carrier := by
    by_cases hle : t i ≤ q j
    · simpa only [max_eq_right hle] using hqmem j
    · simpa only [max_eq_left (le_of_not_ge hle)] using hopen (htopen i)
  have hslab : Icc a (max (t i) (q j)) ⊆ X.domain.regular :=
    fun _ hz => X.regular (X.interval.convex.interior.ordConnected.out hat hmax hz)
  exact ⟨t i, r, q j, y, hr, (htopen i).2.le, hrtime, hri, hNi.le,
    hslab, hqj.le, htj.le, hdi, hFj⟩

set_option maxHeartbeats 2000000 in
-- The contradiction retains the original bad witness and the actual kernel row.
/-- The literal almost-static source profile has a uniform negative entropy
gap when its original two-sided radius is sufficiently small. No endpoint
smooth extension or local-I supplier is assumed. -/
theorem exists_negative_entropy_gap_of_actual_almostStatic_bad_radius
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε η₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧
      ∀ X : ClosedUnitRicciSource.{u} E, ∀ η ∈ Ioo 0 η₀,
        X.kernelStart ≤ X.time - 1 → X.almostStatic η →
        X.radius < ENNReal.ofReal η → X.entropy < -ε := by
  obtain ⟨ε, hε, hregularity⟩ := exists_entropy_regularity_on_original_regular_slabs.{u} hdim
  refine ⟨ε / 2, ε / 4, by positivity, by positivity, ?_⟩
  intro X η hη ha hstatic hbad
  by_contra hN
  obtain ⟨τ, r, s, y, hr, hτ, hrow, hsmall, hentropy, hslab, hs, htime, hy, hRm⟩ :=
    exists_regular_bad_test hε hη.1 (by linarith only [hη.2, hε]) hstatic ha hbad
      (by simpa only [neg_div] using le_of_not_gt hN)
  have hbound := hregularity X (X.time - 1) (max τ s) τ r hr hslab
    (by rw [hrow]) (le_max_left _ _) hτ (by rwa [hrow]) (by rwa [hrow])
    (2 * η) ⟨mul_pos (by norm_num) hη.1, hsmall⟩ s ⟨hs, le_max_right _ _⟩
    (abs_le.mp htime |>.elim (fun h₁ h₂ => ⟨by linarith, by linarith⟩)) y hy
  exact not_lt_of_ge hbound hRm

end RicciFlow.Bamler.Structure
