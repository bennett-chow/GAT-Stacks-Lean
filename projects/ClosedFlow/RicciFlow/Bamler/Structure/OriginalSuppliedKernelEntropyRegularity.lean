/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitEndpointEntropyGap

/-! # Original supplied-kernel entropy regularity through carrier endpoints

Bamler I, Theorem 10.2, applied on interior regular slabs and passed to the
original pole and evaluated carrier faces. This gives the small-entropy
regime of BOTH alternatives of Bamler III, arXiv:2009.03243v2,
`Prop_reg_codim_4`, without splitting or staticity hypotheses. The original
solution interval and supplied kernel are retained; no future extension is used.
-/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
open private interiorSequence interiorSequence_mem_and_tendsto from
  RicciFlow.Bamler.Structure.UnitEndpointEntropyGap
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 2000000 in
-- Several endpoint continuity statements are composed on the packed actual source.
private theorem exists_regular_bad_test_without_static
    {X : ClosedUnitRicciSource.{u} E} {η ε R : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hη : 0 < η) (hsmall : 2 * η < ε)
    (hη1 : η < 1) (ha : X.kernelStart ≤ X.time - R ^ 2)
    (hat : X.time - R ^ 2 ∈ interior X.domain.carrier)
    (hband : Icc (X.time - R ^ 2) X.time ⊆ X.domain.carrier)
    (hbad : X.radius < ENNReal.ofReal (η * R))
    (hN : -ε / 2 ≤ pointedNashEntropy X.data.S.base.metric X.kernel
      (X.time - R ^ 2) X.time X.data.basepoint) :
    ∃ τ r s : ℝ, ∃ y : X.data.M,
      0 < r ∧ τ ≤ X.time ∧ τ - r ^ 2 = X.time - R ^ 2 ∧ 2 * η * R < ε * r ∧
      -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel
        (X.time - R ^ 2) τ X.data.basepoint ∧
      Icc (X.time - R ^ 2) (max τ s) ⊆ X.domain.regular ∧ X.time - R ^ 2 ≤ s ∧
      |s - τ| ≤ (2 * η * R) ^ 2 ∧
      y ∈ riemannianBallOf (X.data.S.base.metric τ) X.data.basepoint (2 * η * R) ∧
      ((2 * η * R)⁻¹) ^ 2 < X.riemannNorm s y := by
  obtain ⟨s, hs, htime, y, hy, hRm⟩ := X.radius_failure_witness (mul_pos hη hR) hbad
  let a := X.time - R ^ 2
  let c := X.time - R ^ 2 / 2
  let t : ℕ → ℝ := fun i => X.time - R ^ 2 * (1 / ((i : ℝ) + 2))
  have hopen : Ioo a X.time ⊆ interior X.domain.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hband)
  have hapos : a < c := by dsimp [a, c]; nlinarith only [sq_pos_of_pos hR]
  have hcT : c < X.time := by dsimp [c]; nlinarith only [sq_pos_of_pos hR]
  have hc : c ∈ interior X.domain.carrier := hopen ⟨hapos, hcT⟩
  have hat0 : a ∈ interior X.domain.carrier := hat
  have hcoeff (i : ℕ) : 0 < 1 / ((i : ℝ) + 2) ∧ 1 / ((i : ℝ) + 2) ≤ 1 / 2 := by
    refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have htband (i : ℕ) : t i ∈ Icc c X.time := by
    have h := hcoeff i
    dsimp [t, c]
    constructor <;> nlinarith only [h.1, h.2, sq_pos_of_pos hR]
  have htopen (i : ℕ) : t i ∈ Ioo a X.time := by
    have h := hcoeff i
    dsimp [t, a]
    constructor <;> nlinarith only [h.1, h.2, sq_pos_of_pos hR]
  have htlim : Tendsto t atTop (𝓝 X.time) := by
    have hlim : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [t, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := X.time)).sub (tendsto_const_nhds.mul hlim)
  have htwithin : Tendsto t atTop (𝓝[Icc c X.time] X.time) :=
    tendsto_nhdsWithin_iff.mpr ⟨htlim, Eventually.of_forall htband⟩
  have hNlim : Tendsto (fun i => pointedNashEntropy X.data.S.base.metric X.kernel
      a (t i) X.data.basepoint) atTop (𝓝 (pointedNashEntropy X.data.S.base.metric X.kernel
      a X.time X.data.basepoint)) := by
    have hh : Tendsto (fun τ => pointedNashEntropy X.data.S.base.metric X.kernel
        a τ X.data.basepoint) (𝓝[Icc c X.time] X.time)
        (𝓝 (pointedNashEntropy X.data.S.base.metric X.kernel a X.time X.data.basepoint)) :=
      pointedNashEntropy_continuousOn_fixed_earlier_time X.isKernel ha hapos
        X.data.basepoint X.time ⟨hcT.le, le_rfl⟩
    exact hh.comp htwithin
  have hrlim : Tendsto (fun i => ε * Real.sqrt (t i - a)) atTop (𝓝 (ε * R)) := by
    have hgap : X.time - a = R ^ 2 := by dsimp [a]; ring
    simpa only [hgap, Real.sqrt_sq hR.le] using
      (tendsto_const_nhds (x := ε)).mul ((htlim.sub (tendsto_const_nhds (x := a))).sqrt)
  have hDlim : Tendsto (fun i => riemannianEDistOf (X.data.S.base.metric (t i))
      X.data.basepoint y) atTop
      (𝓝 (riemannianEDistOf (X.data.S.base.metric X.time) X.data.basepoint y)) := by
    have hh : Tendsto (fun τ => riemannianEDistOf (X.data.S.base.metric τ)
        X.data.basepoint y) (𝓝[X.domain.carrier] X.time)
        (𝓝 (riemannianEDistOf (X.data.S.base.metric X.time) X.data.basepoint y)) :=
      X.pole_distance_continuous y X.time
        (hband ⟨by nlinarith only [sq_nonneg R], le_rfl⟩)
    exact hh.comp
      (tendsto_nhdsWithin_iff.mpr ⟨htlim, Eventually.of_forall fun i =>
        hband ⟨(htopen i).1.le, (htopen i).2.le⟩⟩)
  have hD : riemannianEDistOf (X.data.S.base.metric X.time) X.data.basepoint y <
      ENNReal.ofReal (2 * η * R) :=
    hy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith only [mul_pos hη hR]))
  have htime' : |s - X.time| < (2 * η * R) ^ 2 :=
    htime.trans_lt (by nlinarith only [sq_pos_of_pos (mul_pos hη hR)])
  have hs0 : a < s := by
    have hh := (abs_le.mp htime).1
    have hlt : (η * R) ^ 2 < R ^ 2 := by
      have hh := mul_lt_mul_of_pos_right hη1 hR
      exact (sq_lt_sq₀ (mul_pos hη hR).le hR.le).mpr (by simpa using hh)
    dsimp [a]
    linarith only [hh, hlt]
  have hne : ∀ᶠ i in atTop, -ε < pointedNashEntropy X.data.S.base.metric X.kernel
      a (t i) X.data.basepoint := hNlim.eventually_const_lt (by linarith only [hN, hε])
  obtain ⟨i, hNi, hri, hdi, hti⟩ :=
    (hne.and ((hrlim.eventually_const_lt (mul_lt_mul_of_pos_right hsmall hR)).and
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
  have hinv : (2 * η * R)⁻¹ < (η * R)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (mul_pos hη hR)).mpr (by nlinarith only [mul_pos hη hR])
  have hsq : ((2 * η * R)⁻¹) ^ 2 < ((η * R)⁻¹) ^ 2 :=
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
    fun _ hz => X.regular (X.interval.convex.interior.ordConnected.out hat0 hmax hz)
  exact ⟨t i, r, q j, y, hr, (htopen i).2.le, hrtime, hri, hNi.le,
    hslab, hqj.le, htj.le, hdi, hFj⟩


set_option maxHeartbeats 2000000 in
-- The original source packing and endpoint witness retain dependent manifold instances.
/-- Arbitrary-scale near-maximal entropy controls the ORIGINAL two-sided radius
on every compact connected four-dimensional source, with its supplied kernel.
The constants precede the source manifold, flow, scale and pole. The admitted
strict past margin is precisely the one common to both alternatives of
Proposition 17.1. Neither splitting nor almost staticity is required. -/
theorem exists_small_entropy_original_curvature_radius_bound
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε η₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      ∀ A : ℝ, A ≤ ε → ∀ η ∈ Ioc 0 η₀,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
        [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N],
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J),
      IsSolutionOn S → J.carrier.OrdConnected → interior J.carrier ⊆ J.regular →
      ∀ (K : KernelFunction N) (a T r : ℝ) (p : N), 0 < r →
        Icc (splittingStart T η r) T ⊆ J.carrier →
        a ≤ splittingStart T η r → IsEvolvingHeatKernel S.base.metric a T K →
        -A ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        ENNReal.ofReal (η * r) ≤ curvatureRadius S p T := by
  obtain ⟨ε, hε, hregularity⟩ :=
    exists_entropy_regularity_on_original_regular_slabs.{u} hdim
  refine ⟨ε / 2, min (ε / 4) (1 / 2), by positivity, by positivity,
    min_le_right _ _, ?_⟩
  intro A hA η hη N _ _ _ _ _ _ J S hS hJ hreg K a T r p hr hband ha hK hN
  let X : ClosedUnitRicciSource.{u} E :=
    { domain := J
      data := { M := N, basepoint := p, S := S, isSolution := hS }
      interval := hJ
      regular := hreg
      kernel := K
      kernelStart := a
      time := T
      isKernel := hK }
  have hη1 : η < 1 := lt_of_le_of_lt
    (hη.2.trans (min_le_right _ _)) (by norm_num)
  have hinv : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη1
  have hstart : splittingStart T η r < T - r ^ 2 := by
    dsimp only [splittingStart]
    have hh := mul_lt_mul_of_pos_right hinv (sq_pos_of_pos hr)
    exact sub_lt_sub_left (by simpa only [one_mul] using hh) T
  have hbefore : a ≤ T - r ^ 2 := ha.trans hstart.le
  have hat : T - r ^ 2 ∈ interior J.carrier :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hband))
      ⟨hstart, sub_lt_self _ (sq_pos_of_pos hr)⟩
  by_contra hbad
  obtain ⟨τ, R, s, y, hR, hτ, hrow, hsmall, hentropy, hslab, hs, htime, hy, hRm⟩ :=
    exists_regular_bad_test_without_static (X := X) hr hε hη.1
      (by linarith only [hη.2.trans (min_le_left _ _), hε]) hη1 hbefore hat
      ((Icc_subset_Icc hstart.le le_rfl).trans hband) (lt_of_not_ge hbad)
      (by linarith only [hN, hA])
  have hbound := hregularity X (T - r ^ 2) (max τ s) τ R hR hslab
    (by rw [hrow]) (le_max_left _ _) hτ (by rwa [hrow]) (by rwa [hrow])
    (2 * η * r) ⟨mul_pos (mul_pos (by norm_num) hη.1) hr, hsmall⟩ s ⟨hs, le_max_right _ _⟩
    (abs_le.mp htime |>.elim (fun h₁ h₂ => ⟨by linarith, by linarith⟩)) y hy
  exact not_lt_of_ge hbound hRm

/-- The same unconditional small-entropy theorem controls actual `riemannNorm`
on every STRICTLY smaller two-sided cylinder in the ORIGINAL source interval.
The time endpoints need only belong to the original carrier. -/
theorem exists_small_entropy_original_curvature_control
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε η₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
      ∀ A : ℝ, A ≤ ε → ∀ η ∈ Ioc 0 η₀,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
        [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N],
      ∀ {J : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J),
      IsSolutionOn S → J.carrier.OrdConnected → interior J.carrier ⊆ J.regular →
      ∀ (K : KernelFunction N) (a T r : ℝ) (p : N), 0 < r →
        Icc (splittingStart T η r) T ⊆ J.carrier →
        a ≤ splittingStart T η r → IsEvolvingHeatKernel S.base.metric a T K →
        -A ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        ENNReal.ofReal (η * r) ≤ curvatureRadius S p T ∧
          ∀ ρ ∈ Ioo 0 (η * r), ∀ s ∈ J.carrier,
            s ∈ Icc (T - ρ ^ 2) (T + ρ ^ 2) →
            ∀ y ∈ riemannianBallOf (S.base.metric T) p ρ,
              Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 4
                (metricRm04At (S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  obtain ⟨ε, η₀, hε, hη₀, hcap, hbound⟩ :=
    exists_small_entropy_original_curvature_radius_bound.{u} hdim
  refine ⟨ε, η₀, hε, hη₀, hcap, ?_⟩
  intro A hA η hη N _ _ _ _ _ _ J S hS hJ hreg K a T r p hr hdom ha hK hN
  have hR := hbound A hA η hη N S hS hJ hreg K a T r p hr hdom ha hK hN
  refine ⟨hR, ?_⟩
  intro ρ hρ s hs htime y hy
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound S
      (mul_pos hη.1 hr) hR hρ hs htime hy

end RicciFlow.Bamler.Structure
