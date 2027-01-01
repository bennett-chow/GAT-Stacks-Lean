/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
The book contributors reserve all rights in their original material.
The upstream material described below retains its Apache License 2.0.
Authors: Ricci Flow Stacks Project contributors
-/
/-
Chapter 18. Ricci Flow Stacks Project. Lean 4.35.0-rc3.
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/
import DifferentialGeometry.Analysis.Calculus.UpperSupport.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import DifferentialGeometry.Analysis.ODE.AreaUpperBarrierOffCountableDV
import DifferentialGeometry.Geometry.Hyperbolic.CuspSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvatureCV.Horocycle
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.LengthTopWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.ShortGeodesicScale
import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.P2AdapterImportedMorreyHC2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspCurvatureCV.BoundaryFluxTop
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MorreyBarrierHbConfDV
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowDataFluxST2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.RouteWGlueWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.WindowComparisonWA
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowDataRightST
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.Ims05HC2ClosedIM6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.RetainedBandDataWA2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTopAssemblyV6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.SurgeryTpwTopRangeWA2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.InteriorImmersionHC_KP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.CollarScalarNegHN

/-!
# The finite time available to a persistent compressing disk

The area upper support comes from moving a minimizing disk with a prescribed
boundary. Here `D` is the part of the Gauss–Bonnet term left after both boundary
errors have been paid. This argument needs no differentiability of the least area.
-/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

/-- Integrating factor and primitive for `A' ≤ 3 A / (4(t+c)) − D`. -/
def compensatedArea (c D : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t + c) ^ (-(3 / 4) : ℝ) * A t + 4 * D * (t + c) ^ (1 / 4 : ℝ)

/-- The derivative of the compensated area of a differentiable comparison disk. -/
theorem hasDerivAt_compensatedArea {c D t : ℝ} {B : ℝ → ℝ} {v : ℝ}
    (ht : 0 < t + c) (hB : HasDerivAt B v t) :
    HasDerivAt (compensatedArea c D B)
      ((t + c) ^ (-(3 / 4) : ℝ) * (v - 3 * B t / (4 * (t + c)) + D)) t := by
  have htime : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  have hpow (p : ℝ) : HasDerivAt (fun s : ℝ => (s + c) ^ p)
      (p * (t + c) ^ (p - 1)) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).comp t htime
  change HasDerivAt (fun s : ℝ => (s + c) ^ (-(3 / 4) : ℝ) * B s +
    4 * D * (s + c) ^ (1 / 4 : ℝ)) _ t
  apply (((hpow (-(3 / 4))).mul hB).add ((hpow (1 / 4)).const_mul (4 * D))).congr_deriv
  rw [Real.rpow_sub ht, Real.rpow_one, show (1 / 4 - 1 : ℝ) = -(3 / 4) by norm_num]
  rw [div_mul_eq_div_div]
  ring

/-- A touching disk supplies a touching upper support after the integrating factor. -/
theorem compensatedArea_upper_support {c D t : ℝ} {A B : ℝ → ℝ} {v : ℝ}
    (ht : 0 < t + c) (hcontact : B t = A t) (hmajor : A ≤ᶠ[𝓝[>] t] B)
    (hd : HasDerivAt B v t) (hrate : v ≤ 3 * A t / (4 * (t + c)) - D) :
    ∃ φ : ℝ → ℝ, ∃ d : ℝ, φ t = compensatedArea c D A t ∧
      compensatedArea c D A ≤ᶠ[𝓝[>] t] φ ∧ HasDerivAt φ d t ∧ d ≤ 0 := by
  refine ⟨compensatedArea c D B, _, by simp only [compensatedArea, hcontact],
    ?_, hasDerivAt_compensatedArea ht hd, ?_⟩
  · filter_upwards [hmajor, self_mem_nhdsWithin] with s hs hts
    have hp : 0 < s + c := by linarith [show t < s from hts]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hp.le _)) le_rfl
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.le _)
      (by rw [hcontact]; linarith)

/-- On a continuous window the infimum of disk areas obeys the exact integrated
inequality as soon as touching competitors obey the first variation bound. -/
theorem compensatedArea_antitone {c D T H : ℝ} {A : ℝ → ℝ} (hT : 0 < T + c)
    (hc : ContinuousOn A (Icc T H))
    (hs : ∀ t ∈ Ioo T H, ∃ (B : ℝ → ℝ) (v : ℝ), B t = A t ∧
      A ≤ᶠ[𝓝[>] t] B ∧ HasDerivAt B v t ∧ v ≤ 3 * A t / (4 * (t + c)) - D) :
    AntitoneOn (compensatedArea c D A) (Icc T H) := by
  have hpow (p : ℝ) : ContinuousOn (fun t : ℝ => (t + c) ^ p) (Icc T H) := by
    apply (continuous_id.add continuous_const).continuousOn.rpow_const
    exact fun t ht => Or.inl (show t + c ≠ 0 by linarith [ht.1])
  apply DifferentialGeometry.antitoneOn_of_deriv_upper_support_le_pos
    (((hpow _).mul hc).add (continuousOn_const.mul (hpow _)))
  intro t ht ε hε
  obtain ⟨B, v, he, hm, hd, hv⟩ := hs t ht
  obtain ⟨φ, d, heq, hmajor, hder, hsign⟩ :=
    compensatedArea_upper_support (by linarith [ht.1]) he hm hd hv
  exact ⟨φ, d, heq, hmajor, hder.hasDerivWithinAt, hsign.trans hε.le⟩

/-- A nonnegative area at the later time gives an explicit upper bound on that
time. This also applies after patching smooth windows across surgeries. -/
theorem disk_time_bound {c D T H : ℝ} {A : ℝ → ℝ} (hT : 0 < T + c) (hTH : T ≤ H)
    (hD : 0 < D) (hA : 0 ≤ A H)
    (hbound : compensatedArea c D A H ≤ compensatedArea c D A T) :
    H + c ≤ ((T + c) ^ (1 / 4 : ℝ) +
      ((T + c) ^ (-(3 / 4) : ℝ) * A T) / (4 * D)) ^ (4 : ℕ) := by
  have hH : 0 < H + c := by linarith
  have hx := mul_nonneg (Real.rpow_nonneg hH.le (-(3 / 4) : ℝ)) hA
  change _ + 4 * D * (H + c) ^ (1 / 4 : ℝ) ≤ _ + 4 * D * (T + c) ^ (1 / 4 : ℝ) at hbound
  have hroot : (H + c) ^ (1 / 4 : ℝ) ≤ (T + c) ^ (1 / 4 : ℝ) +
      ((T + c) ^ (-(3 / 4) : ℝ) * A T) / (4 * D) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have hfour := pow_le_pow_left₀ (Real.rpow_nonneg hH.le _) hroot 4
  have heval : ((H + c) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = H + c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
    norm_num
  rwa [heval] at hfour

/-- Equality in the scalar comparison up to a chosen terminal time `H`. This
scalar example calibrates the deadline independently of the geometry of a disk. -/
def equalityArea (c D H t : ℝ) : ℝ :=
  4 * D * (t + c) ^ (3 / 4 : ℝ) * ((H + c) ^ (1 / 4 : ℝ) - (t + c) ^ (1 / 4 : ℝ))

theorem compensated_equalityArea {c D H t : ℝ} (ht : 0 < t + c) :
    compensatedArea c D (equalityArea c D H) t = 4 * D * (H + c) ^ (1 / 4 : ℝ) := by
  have hp := Real.rpow_pos_of_pos ht (3 / 4 : ℝ)
  simp only [compensatedArea, equalityArea, Real.rpow_neg ht.le]
  field_simp [hp.ne']
  ring

theorem hasDerivAt_equalityArea {c D H t : ℝ} (ht : 0 < t + c) :
    HasDerivAt (equalityArea c D H) (3 * equalityArea c D H t / (4 * (t + c)) - D) t := by
  have hd : DifferentiableAt ℝ (equalityArea c D H) t := by
    have hpow (p : ℝ) : DifferentiableAt ℝ (fun z : ℝ => (z + c) ^ p) t :=
      (differentiableAt_id.add_const c).rpow_const (Or.inl ht.ne')
    exact ((differentiableAt_const _).mul (hpow _)).mul ((differentiableAt_const _).sub (hpow _))
  have hc := hasDerivAt_compensatedArea (D := D) ht hd.hasDerivAt
  have he : compensatedArea c D (equalityArea c D H) =ᶠ[𝓝 t]
      fun _ => 4 * D * (H + c) ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_gt_nhds (show -c < t by linarith)] with s hs
    exact compensated_equalityArea (by linarith)
  have hzero := (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t _)
  have hbracket := (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos ht _).ne'
  exact hd.hasDerivAt.congr_deriv (by linarith)

theorem equalityArea_positive_until {c D H t : ℝ} (hD : 0 < D) (ht : 0 < t + c) (htH : t < H) :
    0 < equalityArea c D H t ∧ equalityArea c D H H = 0 := by
  refine ⟨?_, by simp [equalityArea]⟩
  have hdiff := sub_pos.mpr (Real.rpow_lt_rpow ht.le (by linarith : t + c < H + c)
    (by norm_num : 0 < (1 / 4 : ℝ)))
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos ht _)) hdiff

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

/-- The exact integrating factor also works through countably many exceptional
times. The one-sided inputs allow a downward jump at surgery. All hypotheses
refer only to the specified finite interval. -/
theorem compensatedArea_le_of_surgery_comparisons
    {A : ℝ → ℝ} {T H c D : ℝ} {E : Set ℝ} (hE : E.Countable) (hT : 0 < T + c) (hTH : T ≤ H)
    (hleft : ∀ t ∈ Ioc T H, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] t, A t ≤ Real.exp ε * A s)
    (hright : ∀ t ∈ Ico T H ∩ E, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] t, A s ≤ Real.exp ε * A t)
    (hsupp : ∀ t ∈ Ico T H \ E, ∃ (B : ℝ → ℝ) (v : ℝ), B t = A t ∧
      A ≤ᶠ[𝓝[>] t] B ∧ HasDerivAt B v t ∧ v ≤ 3 * A t / (4 * (t + c)) - D) :
    compensatedArea c D A H ≤ compensatedArea c D A T := by
  let F := compensatedArea c D A
  let f : ℝ → ℝ := fun t => F (min t H)
  have hF (t : ℝ) (ht : T ≤ t) (b : ℝ) : ContinuousAt (compensatedArea c D (fun _ => b)) t :=
    (hasDerivAt_compensatedArea (by linarith : 0 < t + c) (hasDerivAt_const t b)).continuousAt
  have hl (t : ℝ) (ht : t ∈ Ioc T H) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ s in 𝓝[<] t, F t ≤ F s + η := by
    have lim : ContinuousAt (fun ε : ℝ => compensatedArea c D
        (fun _ => Real.exp (-ε) * A t) t) 0 := by unfold compensatedArea; fun_prop
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, F t - η < compensatedArea c D
        (fun _ => Real.exp (-ε) * A t) t := lim.continuousWithinAt.tendsto.eventually_const_lt
      (by simpa only [F, compensatedArea, neg_zero, Real.exp_zero, one_mul] using sub_lt_self (F t) hη)
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, he'⟩ := (hp.and he).exists
    have hz := (hF t ht.1.le (Real.exp (-ε) * A t)).continuousWithinAt
      (s := Iio t) |>.tendsto.eventually_const_lt he'
    filter_upwards [hz, hleft t ht ε hε, Ioo_mem_nhdsLT ht.1] with s hs hAs hst
    have hsA : Real.exp (-ε) * A t ≤ A s := by
      rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
      simpa only [mul_comm (Real.exp ε)] using hAs
    have hb : compensatedArea c D (fun _ => Real.exp (-ε) * A t) s ≤ F s :=
      add_le_add (mul_le_mul_of_nonneg_left hsA
        (Real.rpow_nonneg (by linarith [hst.1] : 0 ≤ s + c) _)) le_rfl
    linarith
  have hr (t : ℝ) (ht : t ∈ Ico T H ∩ E) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ s in 𝓝[>] t, F s ≤ F t + η := by
    have lim : ContinuousAt (fun ε : ℝ => compensatedArea c D
        (fun _ => Real.exp ε * A t) t) 0 := by unfold compensatedArea; fun_prop
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, compensatedArea c D (fun _ => Real.exp ε * A t) t < F t + η :=
      lim.continuousWithinAt.tendsto.eventually_lt_const
        (by simpa only [F, compensatedArea, Real.exp_zero, one_mul] using lt_add_of_pos_right (F t) hη)
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, he'⟩ := (hp.and he).exists
    have hz := (hF t ht.1.1 (Real.exp ε * A t)).continuousWithinAt
      (s := Ioi t) |>.tendsto.eventually_lt_const he'
    filter_upwards [hz, hright t ht ε hε, self_mem_nhdsWithin] with s hs hAs hst
    have hb : F s ≤ compensatedArea c D (fun _ => Real.exp ε * A t) s :=
      add_le_add (mul_le_mul_of_nonneg_left hAs
        (Real.rpow_nonneg (by linarith [ht.1.1, show t < s from hst] : 0 ≤ s + c) _)) le_rfl
    exact hb.trans hs.le
  have result : f H ≤ f T := by
    apply DifferentialGeometry.Analysis.le_initial_of_left_lsc_off_countable_DV hE (a := T) _ _ _ H hTH
    · intro t htT _ η hη
      by_cases htH : t ≤ H
      · obtain ⟨p, hp, hsp⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hl t ⟨htT, htH⟩ η hη)
        refine ⟨t - p, sub_pos.mpr hp, fun s _ hps hst _ => ?_⟩
        have h := hsp ⟨by linarith, hst⟩
        change F t ≤ F s + η at h
        simpa only [f, min_eq_left htH, min_eq_left (hst.le.trans htH)] using h
      · refine ⟨t - H, by linarith, fun s _ hs _ _ => ?_⟩
        have hsH : H ≤ s := by linarith
        simp only [f, min_eq_right (by linarith : H ≤ t), min_eq_right hsH]
        linarith
    · intro t htE htT η hη
      by_cases htH : t < H
      · obtain ⟨p, hp, hsp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hr t ⟨⟨htT, htH⟩, htE⟩ η hη)
        refine ⟨min p H - t, sub_pos.mpr (lt_min hp htH), fun s hts hs => ?_⟩
        have hsm : s < min p H := by linarith
        have h := hsp ⟨hts, hsm.trans_le (min_le_left _ _)⟩
        change F s ≤ F t + η at h
        simpa only [f, min_eq_left htH.le, min_eq_left (hsm.le.trans (min_le_right _ _))] using h
      · refine ⟨1, one_pos, fun s hts _ => ?_⟩
        simp only [f, min_eq_right (le_of_not_gt htH), min_eq_right ((le_of_not_gt htH).trans hts.le)]
        linarith
    · intro t htT htE
      by_cases htH : t < H
      · obtain ⟨B, v, he, hm, hd, hv⟩ := hsupp t ⟨⟨htT, htH⟩, htE⟩
        obtain ⟨φ, d, he', hm', hd', hv'⟩ :=
          compensatedArea_upper_support (by linarith : 0 < t + c) he hm hd hv
        refine ⟨φ, d, by simpa only [f, F, min_eq_left htH.le] using he', ?_, hd', hv'⟩
        filter_upwards [hm', Ioo_mem_nhdsGT htH] with s hs hsH
        simpa only [f, F, min_eq_left hsH.2.le] using hs
      · refine ⟨fun _ => F H, 0, by simp [f, min_eq_right (le_of_not_gt htH)], ?_,
          hasDerivAt_const t _, le_rfl⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [f, min_eq_right ((le_of_not_gt htH).trans (show t < s from hs).le), le_refl]
  simpa only [f, F, min_self, min_eq_left hTH] using result

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Hyperbolic GC.Endpoint
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.Geometrization.HamiltonCuspDisk

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Length
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace V] {I : ModelWithCorners ℝ E V}
  {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold I ∞ X]

/-- Mathlib's path length with the tangent norms supplied by the indicated
Riemannian metric, including on a manifold with boundary. -/
def metricPathELength (g : SmoothRiemannianMetric I X) (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : X => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  Manifold.pathELength I γ a b

theorem metricPathELength_eq_lintegral (g : SmoothRiemannianMetric I X) (γ : ℝ → X) (a b : ℝ) :
    metricPathELength g γ a b = ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt
      (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))) := by
  let : RiemannianBundle (fun x : X => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [metricPathELength, pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- A smooth curve on a compact time interval has finite metric length. -/
theorem metricPathELength_ne_top (g : SmoothRiemannianMetric I X) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) : metricPathELength g γ a b ≠ (⊤ : ℝ≥0∞) := by
  let speed (t : ℝ) := Real.sqrt (g.inner (γ t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
  have hc : Continuous speed := (GC.LongTime.CuspP1.continuous_speed_CPA g γ _
    (GC.LongTime.CuspP1.continuous_velocity_CPA γ hγ)).sqrt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hc.continuousOn
  rw [metricPathELength_eq_lintegral]
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal B * volume (Icc a b))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne
  · calc
      _ ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal B := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact ENNReal.ofReal_le_ofReal (hB ⟨t, ht, rfl⟩)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

end Length

/-- The *same* smooth curve at two horospherical depths. No change in slope,
choice of coordinates on the torus, or reparametrization is required. -/
theorem cusp_slice_length (H : HyperbolicCusp) (r : EuclideanHalfSpace 1)
    {γ : ℝ → Torus} (hγ : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ γ) (a b : ℝ) :
    metricPathELength H.metric ((cuspSlice r) ∘ γ) a b =
      ENNReal.ofReal (Real.exp (-(r.val 0) / 2)) * metricPathELength H.torusMetric γ a b := by
  rw [metricPathELength_eq_lintegral, metricPathELength_eq_lintegral, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  have hchain := mfderiv_comp t ((cuspSlice_contMDiff r).mdifferentiable (by simp) (γ t))
    (hγ.mdifferentiable (by simp) t)
  simp only [Function.comp_apply, hchain, ContinuousLinearMap.comp_apply, H.cuspSlice_inner]
  rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Every sufficiently deep copy of the fixed curve is shorter than the chosen
positive length. The initial length is finite because the curve is smooth. -/
theorem eventually_cusp_slice_length_lt (H : HyperbolicCusp) {γ : ℝ → Torus}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ γ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, ∀ (r : ℝ) (hr : R ≤ r),
      metricPathELength H.metric ((cuspSlice (halfPoint r (hR.trans hr))) ∘ γ) a b < ENNReal.ofReal ε := by
  let L := (metricPathELength H.torusMetric γ a b).toReal
  have hdiv : Tendsto (fun r : ℝ => -(r / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
  have hlim : Tendsto (fun r : ℝ => Real.exp (-(r / 2)) * L) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using (Real.tendsto_exp_atBot.comp hdiv).mul_const L
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine ⟨max R 0, le_max_right _ _, fun r hr => ?_⟩
  rw [cusp_slice_length H _ hγ]
  have hL : ENNReal.ofReal L = metricPathELength H.torusMetric γ a b :=
    ENNReal.ofReal_toReal (metricPathELength_ne_top H.torusMetric hγ a b)
  rw [← hL, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) |>.mpr
  change Real.exp (-r / 2) * L < ε
  simpa only [neg_div] using hR r ((le_max_left _ _).trans hr)

/-- Unit-speed torus geodesics in the zero slice have ambient acceleration of
norm precisely one half in the complete hyperbolic model. A truncation can be
chosen at any prescribed depth. -/
theorem unit_horocycle_acceleration {H : FiniteVolumeHyperbolicModel} (τ : HyperbolicTruncation H)
    (j : Fin τ.count) {γ : ℝ → Torus} (hγ : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ γ)
    (hgeo : IsGeodesic (τ.cusp j).torusMetric γ) (t : ℝ)
    (hunit : (τ.cusp j).torusMetric.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) torusModel γ t 1) (mfderiv 𝓘(ℝ, ℝ) torusModel γ t 1) = 1) :
    let β := fun s => τ.cuspMap j (γ s, halfZero)
    let acc := covDerivAlong H.metric β (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β s 1) t
    Real.sqrt (H.metric.inner (β t) acc acc) = 1 / 2 := by
  dsimp only
  rw [GC.LongTime.horocycle_acceleration_CV hγ hgeo]
  let e := fun x : Torus => τ.cuspMap j (cuspSlice halfZero x)
  have hc : ContMDiff torusModel (𝓡 3) ∞ e :=
    (τ.cuspEmbedding j).contMDiff.comp (cuspSlice_contMDiff halfZero)
  have he : ∀ v : TangentSpace torusModel (γ t),
      H.metric.inner (e (γ t)) (mfderiv torusModel (𝓡 3) e (γ t) v)
        (mfderiv torusModel (𝓡 3) e (γ t) v) = (τ.cusp j).torusMetric.inner (γ t) v v := by
    intro v
    dsimp only [e]
    rw [show (fun x : Torus => τ.cuspMap j (cuspSlice halfZero x)) = (τ.cuspMap j) ∘
      (cuspSlice halfZero) from rfl, mfderiv_comp _ ((τ.cuspEmbedding j).contMDiff.mdifferentiable
      (by simp) _) ((cuspSlice_contMDiff halfZero).mdifferentiable (by simp) _)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [τ.cuspIsometry, (τ.cusp j).cuspSlice_inner]
    have hz : halfZero.val 0 = 0 := rfl
    simp [hz]
  change 1 / 2 * H.metric.inner (e (γ t))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ γ) t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ γ) t 1) = _
  rw [mfderiv_comp t (hc.mdifferentiable (by simp) _) (hγ.mdifferentiable (by simp) t)]
  simp only [ContinuousLinearMap.comp_apply, he, hunit, mul_one]

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

/-- The least area of actual spanning disks in the prescribed exterior at time
`t`, using the post-surgery metric and the transported rim on that slice. -/
def meridianArea (M : PrescribedCuspMeridianTop_CPQ cores) (t : ℝ) : ℝ :=
  morreyAreaS F.observation M.exterior.region M.exterior.start M.transported t

/-- Starting sufficiently late, the genuine prescribed meridian has touching
area competitors on every regular window. The Plateau disk, the two boundary
estimates, the comparison-map velocity, the scalar lower bound, and the
Ricci evolution of the window metric are obtained from the native geometry. -/
theorem eventually_meridian_area_support {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T : ℝ, M.exterior.start < T ∧ 1 ≤ T ∧ ∀ t, T ≤ t → t ∉ F.observation.eventTimes →
      ∃ (B : ℝ → ℝ) (v : ℝ), B t = meridianArea M t ∧
        meridianArea M ≤ᶠ[𝓝[>] t] B ∧ HasDerivAt B v t ∧
        v < 3 * meridianArea M t / (4 * (t + profile.scalarShift)) - Real.pi := by
  obtain ⟨T₁, -, hflux⟩ := M.boundary_sub_flux_lt_pi_CV
  obtain ⟨a, ha, T₂, h₂, -, h₂pos, hPlateau⟩ := M.exists_eventual_confined_morrey_disk_HC2 0
  let T := max (max T₁ T₂) (M.exterior.start + 1)
  have h₁T : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have h₂T : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hstart : M.exterior.start < T := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨T, hstart, h₂pos.trans h₂T, ?_⟩
  intro t hTt hevent
  have ht := hstart.trans_le hTt
  obtain ⟨I, D, G, Φ, hI, htI, hG, hD, hG₀, hRic, hΦ, hΦ₀, hspeed, hmaps⟩ :=
    window_data_flux_of_no_event_ST2 cores M.exterior M.model M.port M.loop M.transported
      M.prescribed ht hevent
  obtain ⟨ρ, hρ, hreg, -, -, γU, q, hrim, hemb, hMorrey, hrange, -, -, -, -, hloc⟩ :=
    hPlateau T h₂T t hTt
  have hbar := morreyAreaS_barrier_of_confined_morrey_HC_conf_DV profile M.exterior.region
    M.exterior.start M.transported ht.le (by linarith [h₂pos.trans (h₂T.trans hTt)])
    hI htI hG hD hG₀ hΦ hΦ₀ (fun r hr hrstart => by
      obtain ⟨ι, hi, hγ, hW⟩ := hmaps r hr hrstart
      exact ⟨ι, hi, hγ, mapsTo_iff_image_subset.mpr hW.subset⟩)
    (hRic t htI) a ha ρ hρ hreg γU q hrim hemb hMorrey hrange hloc
  obtain ⟨V, B, v, hV, htV, hd, heq, hmajor, hv⟩ := hbar (by
    intro w Q φ _ hext hφ hm hdeg htrace hconf
    obtain ⟨-, N, hN, hDN, hQ⟩ := hext
    exact hflux t ht.le (h₁T.trans hTt) G Φ hG₀ hspeed _ γU Q φ N hN hDN
      (contMDiff_subtype_val.comp_contMDiffOn hQ) hrim hφ hm hdeg htrace hconf)
  refine ⟨B, v, heq, ?_, hd, hv⟩
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds htV), self_mem_nhdsWithin] with s hVs hts
  exact hmajor s ⟨hVs, ht.le.trans (show t < s from hts).le⟩

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {cores : PersistentHyperbolicCores F K}

/-- One minimizing disk sits inside an open patch on which the stage map carries
its prescribed boundary and has the indicated quadratic metric bound. Before
surgery this is a substantive geometric confinement assertion. -/
def RetainsMeridianDisk (M : PrescribedCuspMeridianTop_CPQ cores)
    {s t : ℝ} (hs : M.exterior.start ≤ s) (ht : M.exterior.start ≤ t) (ε : ℝ) : Prop :=
  ∃ (v : C(closedDisk, (postStage F.observation s).Carrier)) (U : Set (postStage F.observation s).Carrier)
    (φ : (postStage F.observation s).Carrier → (postStage F.observation t).Carrier),
    DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧ DiskWeakJordanTrace (M.transported s hs) v ∧
    range v ⊆ M.exterior.region s ∧ riemannianDiskArea (postMetric F.observation s) v ≤ meridianArea M s ∧
    range v ⊆ U ∧ IsOpen U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U ∧
    MapsTo φ (U ∩ M.exterior.region s) (M.exterior.region t) ∧
    (∀ θ, φ (M.transported s hs θ) = M.transported t ht θ) ∧
    ∀ p ∈ U, ∀ w : TangentSpace (𝓡 3) p, (postMetric F.observation t).inner (φ p)
      (mfderiv (𝓡 3) (𝓡 3) φ p w) (mfderiv (𝓡 3) (𝓡 3) φ p w) ≤
      Real.exp ε * (postMetric F.observation s).inner p w w

theorem RetainsMeridianDisk.area_le {M : PrescribedCuspMeridianTop_CPQ cores}
    {s t ε : ℝ} {hs : M.exterior.start ≤ s} {ht : M.exterior.start ≤ t}
    (h : RetainsMeridianDisk M hs ht ε) :
    meridianArea M t ≤ Real.exp ε * meridianArea M s := by
  obtain ⟨v, U, φ, hv, htrace, hW, hA, hU, hopen, hφ, hmaps, hrim, hg⟩ := h
  exact le_mul_of_smoothTransport_IF F.observation M.exterior.region M.exterior.start M.transported
    (meridianArea M) hs ht (fun _ hv htr hW => morreyAreaS_le F.observation M.exterior.region M.exterior.start
    M.transported t ht hv htr hW) (Real.exp_pos _) v hv htrace hW hA φ hopen hU hφ hmaps hrim hg

private theorem meridianArea_rebase (M : PrescribedCuspMeridianTop_CPQ cores)
    {T s : ℝ} (hT : M.exterior.start ≤ T) (hs : T ≤ s) :
    morreyAreaS F.observation M.exterior.region T (fun t ht => M.transported t (hT.trans ht)) s =
      meridianArea M s := by
  rw [meridianArea, morreyAreaS_eq _ _ _ _ _ hs, morreyAreaS_eq _ _ _ _ _ (hT.trans hs)]

/-- After a late starting time the surgery rule is needed only on the incoming
side of an event. On regular windows and on the outgoing side we derive the
disk comparison by transporting actual minimizers through smooth stage maps. -/
theorem eventually_one_sided_disk_transport (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T₀ : ℝ, ∃ h₀ : M.exterior.start < T₀, ∀ (t : ℝ) (ht : T₀ < t) (ε : ℝ), 0 < ε →
      (t ∉ F.observation.eventTimes →
        ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s,
          RetainsMeridianDisk M hs (h₀.trans ht).le ε) ∧
      (∀ᶠ s in 𝓝[>] t, ∀ hs : M.exterior.start ≤ s,
        RetainsMeridianDisk M (h₀.trans ht).le hs ε) := by
  obtain ⟨Ta, ha, -, -, hmin⟩ := exists_smooth_minimizer_HC2_WA M 0
  let T₀ := max Ta (M.exterior.start + 1)
  have h₀ : M.exterior.start < T₀ := (lt_add_one _).trans_le (le_max_right _ _)
  have ha₀ : Ta ≤ T₀ := le_max_left _ _
  let γ : (t : ℝ) → T₀ ≤ t → freeLoop (postStage F.observation t).Carrier :=
    fun t ht => M.transported t (h₀.le.trans ht)
  have hmin' : ∀ s (hs : T₀ ≤ s), ∃ v : C(closedDisk, (postStage F.observation s).Carrier),
      DiskSmoothUpToBoundary (E := EuclideanSpace ℝ (Fin 3)) v ∧ DiskWeakJordanTrace (γ s hs) v ∧
      range v ⊆ M.exterior.region s ∧ riemannianDiskArea (postMetric F.observation s) v ≤
        morreyAreaS F.observation M.exterior.region T₀ γ s := by
    intro s hs
    obtain ⟨v, hsm, htr, hW, hA⟩ := hmin T₀ ha₀ s hs
    exact ⟨v, hsm, htr, hW, hA.le⟩
  refine ⟨T₀, h₀, ?_⟩
  intro t ht ε hε
  have hstart := h₀.trans ht
  constructor
  · intro hregular
    obtain ⟨I, D, G, Φ, hI, htI, hG, hD, hG₀, -, hΦ, hΦ₀, hi⟩ :=
      window_data_of_no_event_ST cores M.exterior M.model M.port M.loop M.transported
        M.prescribed hstart hregular
    have hopen := hI.inter D.regular_isOpen
    have htJ : t ∈ I ∩ D.regular := ⟨htI, mem_of_mem_nhds hD⟩
    have hcmp (e : ℝ) (he : 0 < e) := eventually_comparison_of_window_WA G D hG hopen.uniqueDiffOn
      (fun r hr => D.regular_subset hr.2) htJ (fun p => Φ p.1 p.2)
      (hΦ.mono (prod_mono inter_subset_left subset_rfl)) (fun x => by rw [hΦ₀]; rfl) he
    have hc := ht_left_of_window_WA F.observation M.exterior.region T₀ γ ht.le hmin' hI htI hG₀
      (fun r hr hr₀ => hi r hr (h₀.le.trans hr₀)) (fun e he => by
        have hc := hcmp e he
        rw [hopen.nhdsWithin_eq htJ] at hc
        exact hc.mono fun _ hh p w => (hh p w).1) ε hε
    obtain ⟨δ, hδ, hmove⟩ := hc
    filter_upwards [Ioo_mem_nhdsLT ht, Ioo_mem_nhdsLT (show t - δ < t by linarith)] with s hs hs'
    intro hss
    obtain ⟨v, U, φ, hsm, htr, hW, hA, hrest⟩ := hmove s hs.1.le hs'.1 hs.2
    exact ⟨v, U, φ, hsm, htr, hW, hA.trans_eq (meridianArea_rebase M h₀.le hs.1.le), hrest⟩
  · obtain ⟨v, hsm, htr, hW, hA⟩ := hmin' t ht.le
    obtain ⟨b₁, htb₁, hreg⟩ := exists_noEvent_right_interval_ST F.observation t
    obtain ⟨b, D, G, Φ, htb, -, hG, hI, -, hG₀, -, -, hΦ, hΦ₀, hi⟩ :=
      window_data_right_of_no_event_ST cores M.exterior M.model M.port M.loop M.transported
        M.prescribed hstart htb₁ hreg
    have hcmp := eventually_comparison_of_window_WA G D hG (uniqueDiffOn_Ico t b) hI
      (left_mem_Ico.2 htb) (fun p => Φ p.1 p.2) hΦ (fun x => by rw [hΦ₀]; rfl) hε
    have hfilter : 𝓝[>] t ≤ 𝓝[Ico t b] t := nhdsWithin_le_of_mem (Ico_mem_nhdsGT htb)
    have hcmp' := hcmp.filter_mono hfilter
    filter_upwards [hcmp', Ioo_mem_nhdsGT htb] with s hs hsI
    intro hss
    obtain ⟨ι, hι, hrim, hregion⟩ := hi s ⟨hsI.1.le, hsI.2⟩ hss
    refine ⟨v, univ, (Φ s).trans ι, hsm, htr, hW, hA.trans_eq (meridianArea_rebase M h₀.le ht.le),
      subset_univ _, isOpen_univ, ((Φ s).trans ι).contMDiff.contMDiffOn,
      fun p hp => hregion.subset ⟨p, hp.2, rfl⟩, hrim, ?_⟩
    intro p _ w
    have hmetric := (hs p w).2
    rw [hι, hG₀] at hmetric
    rw [← pullbackMetricCross_trans_inner_WA, Diffeomorph.pullbackMetricCross_inner] at hmetric
    exact hmetric

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.LongTime GC.LongTime.CuspP1
open scoped Topology

namespace RicciFlow.Geometrization.HamiltonCuspDisk

universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {cores : PersistentHyperbolicCores F K}

/-- Once the incoming disk stays in a retained patch at each intervening
surgery, its nonnegative area at `H` forces an explicit bound on `H`.
No Plateau, chart velocity, local differential inequality, comparison of areas,
or differentiability of the infimum is assumed. In particular, the initial
area at `T` is computed on that slice of the same flow. -/
theorem fixed_meridian_time_bound {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T₀ : ℝ, M.exterior.start < T₀ ∧
      ∀ {T H : ℝ}, T₀ ≤ T → T ≤ H →
      (∀ t ∈ Ioc T H ∩ F.observation.eventTimes, ∀ ht : M.exterior.start ≤ t,
        ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s, RetainsMeridianDisk M hs ht ε) →
      H + profile.scalarShift ≤ ((T + profile.scalarShift) ^ (1 / 4 : ℝ) +
        ((T + profile.scalarShift) ^ (-(3 / 4) : ℝ) * meridianArea M T) / (4 * Real.pi)) ^ (4 : ℕ) := by
  obtain ⟨Ta, hMa, h1, hsupp⟩ := eventually_meridian_area_support profile M
  obtain ⟨Tb, hMb, htrans⟩ := eventually_one_sided_disk_transport M
  let T₀ := max Ta (Tb + 1)
  have ha : Ta ≤ T₀ := le_max_left _ _
  have hb : Tb < T₀ := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨T₀, hMa.trans_le ha, ?_⟩
  intro T H hT hTH hbefore
  have hTpos : 0 < T + profile.scalarShift := by linarith [h1.trans (ha.trans hT), profile.scalarShift_pos]
  apply disk_time_bound hTpos hTH Real.pi_pos (morreyAreaS_nonneg _ _ _ _ H)
  apply compensatedArea_le_of_surgery_comparisons (countable_eventTimes_WA F.observation) hTpos hTH
  · intro t ht ε hε
    have hbt := hb.trans_le (hT.trans ht.1.le)
    have hstart := hMb.trans hbt
    have hmove : ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s, RetainsMeridianDisk M hs hstart.le ε := by
      by_cases hE : t ∈ F.observation.eventTimes
      · exact hbefore t ⟨ht, hE⟩ hstart.le ε hε
      · exact (htrans t hbt ε hε).1 hE
    filter_upwards [hmove, Ioo_mem_nhdsLT hstart] with s hs hst
    exact (hs hst.1.le).area_le
  · intro t ht ε hε
    have hbt := hb.trans_le (hT.trans ht.1.1)
    filter_upwards [(htrans t hbt ε hε).2, self_mem_nhdsWithin] with s hs hst
    exact (hs ((hMb.trans hbt).le.trans (show t < s from hst).le)).area_le
  · intro t ht
    obtain ⟨B, v, he, hm, hd, hv⟩ := hsupp t (ha.trans (hT.trans ht.1.1)) ht.2
    exact ⟨B, v, he, hm, hd, hv.le⟩

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.Geometrization.HamiltonCuspDisk
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}

/-- Every recorded retained sphere in a sufficiently accurate surgery is
disjoint from an immersed Morrey disk with negative scalar curvature on its
rim, throughout a left neighborhood of the event. The band and its curvature,
scale, gradient and distance estimates are obtained from the cutoff record. -/
theorem negative_rim_disk_misses_recorded_necks
    (N : ℕ) (i : Fin (F.observation.history N).eventCount) {p : CutoffParameters}
    (R : GeometricCutoffRecord (F.observation.history N) i p)
    (hδ : ∀ b : ((F.observation.history N).event i).RetainedBoundaryIndex,
      R.delta b.1.1 ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsh : s ≤ (F.observation.history N).horizon)
      (hact : (F.observation.history N).activeStage ⟨s, hs0, hsh⟩ = i.castSucc),
      (F.observation.history N).time i.succ - d ≤ s → s < (F.observation.history N).time i.succ →
      ∀ (b : ((F.observation.history N).event i).RetainedBoundaryIndex)
        (U : Opens (postStage F.observation s).Carrier) (G : SmoothRiemannianMetric (𝓡 3) U)
        (γ : freeLoop U) (q : C(closedDisk, U)),
        IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ → IsMorreyDisk G γ q →
        (∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
          G.inner y = ((postMetric F.observation s).restrictOpen U).inner y) →
        (∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
          ∀ z ∈ Metric.ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z)) →
        let w := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, (postStage F.observation s).Carrier)).comp q
        (∀ θ : loopCircle, metricScalarAt (postMetric F.observation s) (diskTrace w θ) < 0) →
        Disjoint (range w) (sliceHomeo_SG2 F.observation N i s hs0 hsh hact '' neckSlab_SG2 R b {50}) := by
  obtain ⟨d, hd, hbands⟩ := retained_band_data_WA2 N i R hδ
  refine ⟨d, hd, ?_⟩
  intro s hs0 hsh hact hlow hhi b U G γ q hγ hMor hloc himm w hnegative
  obtain ⟨Nb, Z, c, hc, hN, hZ, hcl, hdZ, hR, hseam⟩ := hbands s hs0 hsh hact hlow hhi b
  let gs := scaleMetric c hc (postMetric F.observation s)
  let band := {p | p ∈ Nb ∧ |Z p| < 20}
  have hclosed : IsClosed {p | 0 ≤ metricScalarAt gs p} :=
    isClosed_le continuous_const (metricScalar_smooth gs).continuous
  have hband : closure band ⊆ {p | 0 ≤ metricScalarAt gs p} :=
    closure_minimal (fun x hx => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hR x hx.1 hx.2)) hclosed
  have htrace (θ : loopCircle) : diskTrace w θ ∉ closure band := by
    intro hx
    have hp : 0 ≤ metricScalarAt gs (diskTrace w θ) := hband hx
    rw [show gs = scaleMetric c hc (postMetric F.observation s) from rfl,
      metricScalarAt_scaleMetric] at hp
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (inv_pos.mpr hc) (hnegative θ))
  have hstable := fun (σ : ℝ) (hσ : 0 < σ) =>
    ims05_radius_bound_HC2_closed_IM6 s U G γ q Set.univ hγ hMor hloc (subset_univ _)
      (by simp) himm hσ
  have hno := not_mem_middle_sphere_of_stability_bound_NK gs
    (diskSmoothInterior_comp_val_IM6 (E := EuclideanSpace ℝ (Fin 3)) hMor.smoothInterior)
    hN hZ hcl hdZ hR htrace (ims05_radius_bound_scale_IM6 c hc (postMetric F.observation s)
      hstable (σ := 1 / 2) (by norm_num))
  rw [Set.disjoint_left]
  rintro z ⟨a, rfl⟩ hmiddle
  exact hno a (hseam hmiddle)

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.LongTime GC.LongTime.CuspP1
open scoped Topology Manifold ContDiff

namespace RicciFlow.Geometrization.HamiltonCuspDisk
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}
  {K : ℕ} {cores : PersistentHyperbolicCores F K}

/-- The incoming cutoff comparison is a theorem for the actual analytically
admissible surgery with decaying accuracy. All area estimates use its own stages. -/
theorem eventually_incoming_meridian_disk {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T : ℝ, M.exterior.start ≤ T ∧ ∀ (t : ℝ), T < t → t ∈ F.observation.eventTimes →
      ∀ htstart : M.exterior.start ≤ t, ∀ ε > (0 : ℝ),
        ∀ᶠ s in 𝓝[<] t, ∀ hs : M.exterior.start ≤ s, RetainsMeridianDisk M hs htstart ε := by
  obtain ⟨Bc, hcollar⟩ := exists_late_collar_SG profile hdec
  obtain ⟨Bδ, hδ⟩ := hdec (1 / 40000) (by norm_num)
  obtain ⟨Bneg, hnegative⟩ := cores.accuracy_decay (1 / 2000) (by norm_num)
  obtain ⟨Bstable, hstable⟩ := h6_of_HC2_closed_IM6 M
  obtain ⟨d, hd, Bdisk, hstartDisk, -, -, hPlateau⟩ :=
    M.exists_eventual_confined_morrey_disk_interior_immersion_HC_KP M.exterior.start
  let T := max (max Bc Bδ) (max Bneg (max Bstable Bdisk))
  have hBc : Bc ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hBδ : Bδ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hBneg : Bneg ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hBstable : Bstable ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBdisk : Bdisk ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨T, hstartDisk.trans hBdisk, ?_⟩
  intro t₀ ht₀ hE hstart ε hε
  have hlate := (hstartDisk.trans hBdisk).trans_lt ht₀
  obtain ⟨N, Fs, Ls, hFL, J, hJh, hst, htJ, a, b, hJab, htab, hEab, Φ, C, ha,
    -, hJo, ⟨w₀⟩, -, -, -, -, -, hleft, hright, hrim, htransport⟩ :=
    exists_tpw_Top_range_WA2 cores M hlate
  obtain ⟨i, hi, rfl, rfl⟩ :=
    window_event_stages_SG2 F.observation N hE hJo hJh htJ hleft hright
  have hcol : ∀ j : ((F.observation.history N).event i).RetainedBoundaryIndex,
      100 < (((profile.records N i).static j).delta)⁻¹ := fun j =>
    hcollar N i j (by change Bc < (F.observation.history N).time i.succ; rw [hi]; exact hBc.trans_lt ht₀)
  have hsmall : ∀ j : ((F.observation.history N).event i).RetainedBoundaryIndex,
      (profile.records N i).delta j.1.1 ≤ 1 / 40000 := by
    intro j
    have h := (profile.records N i).delta_le j.1.1
    rw [profile.accuracy_eq] at h
    exact h.trans (hδ _ (by change Bδ < (F.observation.history N).time i.succ; rw [hi]; exact hBδ.trans_lt ht₀)).le
  obtain ⟨KD, hcompact, hconf⟩ :=
    exists_retained_confinement_WA2 M N i (profile.records N i) hcol hFL J hJh hst
  obtain ⟨d₁, hd₁, hslab⟩ :=
    scalar_nonneg_on_retained_slab_NK2 F.observation N i (profile.records N i) hsmall
  obtain ⟨d₂, hd₂, hband⟩ := retained_band_data_WA2 N i (profile.records N i) hsmall
  obtain ⟨η, hη, hmetric⟩ := htransport KD hcompact ε hε
  filter_upwards [Ioo_mem_nhdsLT ht₀, Ioo_mem_nhdsLT ha,
      Ioo_mem_nhdsLT (show t₀ - d₁ < t₀ by linarith),
      Ioo_mem_nhdsLT (show t₀ - d₂ < t₀ by linarith),
      Ioo_mem_nhdsLT (show t₀ - η < t₀ by linarith)] with s hsT hsa hs₁ hs₂ hsη
  intro hs
  have hsab : s ∈ Icc a b := ⟨hsa.1.le, hsT.2.le.trans htab.2⟩
  have hsJ := hJab hsab
  have hact := hleft s (hJh s hsJ).1 (hJh s hsJ).2 hsJ hsT.2
  obtain ⟨hopen, hsmooth, hmaps, htrace, hmetric'⟩ :=
    hmetric s hsab hsT.2 (abs_lt.mpr ⟨by linarith [hsη.1], by linarith [hsT.2]⟩) w₀
  have hs₁' : (F.observation.history N).time i.succ - d₁ ≤ s := by rw [hi]; exact hs₁.1.le
  have hs₂' : (F.observation.history N).time i.succ - d₂ ≤ s := by rw [hi]; exact hs₂.1.le
  have hs' : s < (F.observation.history N).time i.succ := by rw [hi]; exact hsT.2
  have hsDisk := hBdisk.trans hsT.1.le
  obtain ⟨ρ, hρ, hregion, -, -, γU, q, hγ, hsm, hm, hW, hint, -, -, hweak, hloc,
    ⟨Q, hQ⟩, himm⟩ := hPlateau Bdisk le_rfl s hsDisk
  have hkept := hconf s hs hsJ hact (hrim s hsab)
    (cores.scalar_neg_on_collar_of_accuracy_HN M.model (M.exterior.after_cores.trans hs)
      (hnegative s (hBneg.trans hsT.1.le)).le)
    (hslab s (hJh s hsJ).1 (hJh s hsJ).2 hact hs₁' hs')
    (hband s (hJh s hsJ).1 (hJh s hsJ).2 hact hs₂' hs')
    (hstable s hs (hBstable.trans hsT.1.le)) _ _ γU q hsm hm
    (fun z => (hloc z).mono fun y hy => hy.1) hweak hW hint himm
  have hA := morreyAreaS_eq_area_HC_AT F.observation M.exterior.region Bdisk
    (fun t ht => M.transported t (hstartDisk.trans ht)) s hsDisk d hd ρ hρ hregion γU q hγ hsm hm hW
  refine ⟨_, _, _, (hQ.comp ⟨Subtype.val, continuous_subtype_val⟩ contMDiff_subtype_val).smoothUpToBoundary,
    hweak, hW, hA.symm.le.trans_eq (meridianArea_rebase M hstartDisk hsDisk), hkept,
    hopen, hsmooth, hmaps, htrace, fun p hp w => hmetric' p (image_mono interior_subset hp) w⟩

/-- If a primitive compressing meridian persisted in the exterior, the same
finite time would bound every sufficiently late slice. -/
theorem no_persistent_compressing_meridian {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    IsEmpty (PrescribedCuspMeridianTop_CPQ cores) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨T₀, -, hend⟩ := fixed_meridian_time_bound profile M
  obtain ⟨Tb, -, hin⟩ := eventually_incoming_meridian_disk profile hdec M
  let T := max T₀ Tb
  let B := ((T + profile.scalarShift) ^ (1 / 4 : ℝ) +
    ((T + profile.scalarShift) ^ (-(3 / 4) : ℝ) * meridianArea M T) / (4 * Real.pi)) ^ (4 : ℕ)
  let H := max T (B - profile.scalarShift + 1)
  have hH := hend (le_max_left _ _ : T₀ ≤ T) (le_max_left _ _ : T ≤ H)
    (fun t ht hstart => hin t ((le_max_right _ _ : Tb ≤ T).trans_lt ht.1.1) ht.2 hstart)
  change H + profile.scalarShift ≤ B at hH
  have hHigh : B - profile.scalarShift + 1 ≤ H := le_max_right _ _
  linarith

/-- The peripheral torus injects into its reconstructed slice component. If there were a
kernel, the native persistence theorem would supply the prescribed compressing
meridian eliminated by the disk-area argument. -/
theorem cusp_incompressible_via_fixed_meridian (hK : lateDerivativeOrder ≤ K)
    {δ : ℝ → ℝ} (profile : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices)
    (j : ℕ) (hj : L.first ≤ j) (C : ConnectedComponents (slices j).stage.Carrier)
    (s : Fin (L.decomposition j C).boundary.count) (x : GC.Endpoint.Torus) :
    Function.Injective (FundamentalGroup.map ((L.decomposition j C).reconstructionAtlas.torusInPrime
      (L.decomposition j C).reconstruction s) x) := by
  by_contra h
  obtain ⟨M⟩ := exists_primitive_meridian_top_CPA3 K hK δ ⟨profile⟩ hdec L j hj C s x h
  exact (no_persistent_compressing_meridian (cores := L.cores) profile hdec).false M

end RicciFlow.Geometrization.HamiltonCuspDisk

open RicciFlow.Geometrization.HamiltonCuspDisk
#print axioms GC.LongTime.CuspP1.ims05_radius_bound_HC2_closed_IM6
#print axioms GC.LongTime.CuspP1.retained_band_data_WA2
#print axioms negative_rim_disk_misses_recorded_necks
#print axioms GC.LongTime.CuspP1.exists_primitive_meridian_top_CPA3
#print axioms eventually_incoming_meridian_disk
#print axioms fixed_meridian_time_bound
#print axioms no_persistent_compressing_meridian
#print axioms cusp_incompressible_via_fixed_meridian

/-
Portions of the cutoff-window comparison adapt the proof of
GC.LongTime.CuspP1.hpkt_of_leaves_WA2 in DifferentialGeometry:
Copyright 2026 The DifferentialGeometry contributors.
Upstream file: DifferentialGeometry/Geometry/Flow/RicciFlow/LongTime/CuspP1/HtLeftPacketLeavesWA2.lean
Revision: bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
The book proves its direct left-filter conclusion for a specific minimizing
disk, uses the collar accuracy on the marked model, and integrates the result
to an explicit deadline and a based fundamental-group statement.
The license of the upstream material follows.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
