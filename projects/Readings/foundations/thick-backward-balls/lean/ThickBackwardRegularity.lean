/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.NoncollapseLocalization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Background
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.LocalMetricBallContainment
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
import DifferentialGeometry.Geometry.Comparison.Volume.PointedLimitAVR
import DifferentialGeometry.Geometry.Comparison.Variation.ArcLengthContinuity
import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.ParabolicTerminalBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyCurvatureBound

section

/-! # Earlier test balls inside the regular region of a thick slice

Kleiner–Lott's proof of Corollary 81.3 first obtains backward regularity at
a nearby center. The estimates below construct the hypotheses of 84.1 at *each*
slightly earlier time there. Only the terminal ball is controlled in space.
-/

noncomputable section

open Set Function Manifold MeasureTheory Bundle
open scoped Manifold ENNReal ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.ThickBackward

open Geometry.Curvature Geometry.Riemannian Geometry.Metric Tensor0SBundle Integral.Measure
open Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

private local instance : IsManifold ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- Fix one space region by using the terminal metric. On it curvature bounds
the distortion between the terminal metric and any metric in a short time slab.
Only the curvature on this terminal region along its worldlines is used. -/
theorem metric_factor_four_on_backward_slab {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    {T d K : ℝ} (hK : 0 < K) (hshort : 18 * K * d ^ 2 ≤ Real.log 2)
    (hcarrier : Icc (T - 2 * d ^ 2) T ⊆ D.carrier)
    (hreg : Ioo (T - 2 * d ^ 2) T ⊆ D.regular) (x : M)
    (hRm : ∀ u ∈ Icc (T - 2 * d ^ 2) T,
      Real.sqrt (normSq0S (S.base.metric u) x 4 (S.base.rm04 u x)) ≤ K)
    {s : ℝ} (hs : s ∈ Icc (T - 2 * d ^ 2) T) (v : TangentSpace ThreeModel x) :
    (S.base.metric s).inner x v v ≤ 4 * (S.base.metric T).inner x v v ∧
      (S.base.metric T).inner x v v ≤ 4 * (S.base.metric s).inner x v v := by
  have hT : T ∈ Icc (T - 2 * d ^ 2) T := ⟨by nlinarith [sq_nonneg d], le_rfl⟩
  have he : Real.exp (2 * (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
      Real.sqrt (K ^ 2) * |s - T|) ≤ 4 := by
    rw [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace], Real.sqrt_sq hK.le,
      abs_of_nonpos (sub_nonpos.mpr hs.2)]
    norm_num only [Nat.cast_ofNat]
    have hlog : Real.log 2 + Real.log 2 = Real.log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 4), Real.exp_le_exp, ← hlog]
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hs.1)]
  have hsq (u) (hu : u ∈ Icc (T - 2 * d ^ 2) T) := (Real.sqrt_le_iff.mp (hRm u hu)).2
  have h₁ := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hreg x hsq hs hT v).2
  have h₂ := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hreg x hsq hT hs v).2
  rw [abs_sub_comm T s] at h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right he (metric_inner_self_nonneg _ _ _)),
    h₂.trans (mul_le_mul_of_nonneg_right he (metric_inner_self_nonneg _ _ _))⟩

variable [SigmaCompactSpace M]

/-- At every time s in the last d², the fresh ball B_s(p,d) fits in the known
smooth region, its own d² of past also fits in time, and the curvature and
volume tests for Kleiner–Lott 84.1 hold with a single lower volume ratio. -/
theorem backward_test_balls_at_every_time {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S) (p : M)
    {T d R K κ : ℝ} (hd : 0 < d) (hR : 4 * d ≤ R) (hK : 0 < K)
    (hshort : 18 * K * d ^ 2 ≤ Real.log 2) (hsmall : 3 * K * d ^ 2 ≤ 1)
    (hcarrier : Icc (T - 2 * d ^ 2) T ⊆ D.carrier)
    (hreg : Ioo (T - 2 * d ^ 2) T ⊆ D.regular)
    (hRm : ∀ u ∈ Icc (T - 2 * d ^ 2) T, ∀ x ∈ riemannianClosedBallOf (S.base.metric T) p R,
      Real.sqrt (normSq0S (S.base.metric u) x 4 (S.base.rm04 u x)) ≤ K)
    (hvol : ENNReal.ofReal (κ * (d / 2) ^ 3) ≤
      riemannianVolumeMeasure ThreeModel M (S.base.metric T)
        (riemannianBallOf (S.base.metric T) p (d / 2)))
    {s : ℝ} (hs : s ∈ Icc (T - d ^ 2) T) :
    Icc (s - d ^ 2) s ⊆ Icc (T - 2 * d ^ 2) T ∧
      riemannianBallOf (S.base.metric s) p d ⊆ riemannianBallOf (S.base.metric T) p R ∧
      (∀ u ∈ Icc (s - d ^ 2) s, ∀ x ∈ riemannianBallOf (S.base.metric s) p d,
        Real.sqrt (normSq0S (S.base.metric u) x 4 (S.base.rm04 u x)) ≤ 1 / (3 * d ^ 2)) ∧
      ENNReal.ofReal (κ / 64 * d ^ 3) ≤ riemannianVolumeMeasure ThreeModel M (S.base.metric s)
        (riemannianBallOf (S.base.metric s) p d) := by
  let g := S.base.metric T
  let h := S.base.metric s
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace ThreeModel M
  let : T3Space M := inferInstance
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have htime : Icc (s - d ^ 2) s ⊆ Icc (T - 2 * d ^ 2) T := by
    intro u hu
    exact ⟨by linarith [hs.1, hu.1], hu.2.trans hs.2⟩
  have hss : s ∈ Icc (T - 2 * d ^ 2) T := htime ⟨by nlinarith [sq_nonneg d], le_rfl⟩
  have hcomp (x) (hx : x ∈ riemannianClosedBallOf g p R) (v : TangentSpace ThreeModel x) :
      h.inner x v v ≤ 4 * g.inner x v v ∧ g.inner x v v ≤ 4 * h.inner x v v :=
    metric_factor_four_on_backward_slab S hS hK hshort hcarrier hreg x
      (fun u hu => hRm u hu x hx) hss v
  have hRpos : 0 < R := (by linarith)
  have hcap : riemannianBallOf h p d ⊆ riemannianBallOf g p R := by
    have h := riemannianEDistOf_ball_subset_of_local_quad g h p p hRpos
      (by norm_num : 0 < (4 : ℝ)) (by rw [riemannianEDistOf_self, ENNReal.ofReal_pos]; positivity)
      (fun x hx v => (hcomp x hx.le v).2)
    norm_num at h
    exact (riemannianBallOf_mono _ _ (show d ≤ R / 4 by linarith)).trans h
  have hother : riemannianBallOf g p (d / 2) ⊆ riemannianBallOf h p d := by
    let Φ : PartialDiffeomorph ThreeModel ThreeModel M M ∞ := PartialDiffeomorph.refl M
    intro x hx
    have hR' := riemannianBallOf_mono g p (show d / 2 ≤ R by linarith) hx
    have hh := Perelman.KappaSolutions.edistOf_map_le_of_metric_upper_on_ball g h Φ p x hRpos
      (by norm_num : 0 < (2 : ℝ)) (Set.subset_univ _) (fun y hy v => ?_) hR'
    · change riemannianEDistOf h p x < ENNReal.ofReal d
      refine hh.trans_lt ?_
      rw [show d = 2 * (d / 2) by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top hx
    · simp only [Φ, PartialDiffeomorph.refl, PartialEquiv.refl_coe, mfderiv_id]
      norm_num
      exact (hcomp y hy v).1
  refine ⟨htime, hcap, ?_, ?_⟩
  · intro u hu x hx
    have hx' : riemannianEDistOf g p x < _ := hcap hx
    exact (hRm u (htime hu) x hx'.le).trans ((le_div_iff₀ (by positivity)).mpr (by linarith))
  · have hv := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le h g
      (C := 4) (by norm_num) (isOpen_riemannianBallOf g p (d / 2)).measurableSet
      (fun y hy v => ?_)
    · have hbudget := hvol.trans (hv.trans (mul_le_mul' le_rfl (measure_mono hother)))
      rw [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] at hbudget
      norm_num at hbudget
      rw [show κ / 64 * d ^ 3 = κ * (d / 2) ^ 3 / 8 by ring,
        ENNReal.ofReal_div_of_pos (by norm_num)]
      apply (ENNReal.div_le_iff (by norm_num) ENNReal.ofReal_ne_top).mpr
      norm_num
      exact hbudget.trans_eq (mul_comm _ _)
    · have hyR : riemannianEDistOf g p y < ENNReal.ofReal R :=
        riemannianBallOf_mono g p (show d / 2 ≤ R by linarith) hy
      exact (hcomp y hyR.le v).2

end DifferentialGeometry.PDE.RicciFlow.ThickBackward

end

end

section

/-! # A path cannot escape the controlled moving balls

A path starting at q has short terminal length. Curvature is only controlled
inside a ball of fixed radius about q in each moving metric. A first-exit
argument gives a bound on the length of this same path at all earlier times.
-/

noncomputable section

open Set Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow.ThickBackward

open Geometry.Curvature Geometry.Riemannian Surgery.Topology Tensor0SBundle

private theorem no_first_exit_for_lengths {L : ℝ → ℝ} {a b c r : ℝ}
    (hcont : ContinuousOn L (Icc a b)) (hstart : L b ≤ c) (hbuffer : c < r)
    (hcontrol : ∀ s ∈ Icc a b, (∀ t ∈ Icc s b, L t < r) → L s ≤ c) :
    ∀ s ∈ Icc a b, L s ≤ c := by
  have hsafe : ∀ s ∈ Icc a b, L s < r := by
    by_contra! fail
    obtain ⟨s, hs, hbad⟩ := fail
    let bad := Icc a b ∩ L ⁻¹' Ici r
    have hclosed : IsClosed bad := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcpt : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨u, hu⟩ := hcpt.exists_isGreatest ⟨s, hs, hbad⟩
    have huI : u ∈ Icc a b := hu.1.1
    have huL : r ≤ L u := hu.1.2
    let k := (c + r) / 2
    have hku : k < L u := by dsimp [k]; linarith
    have hkb : L b < k := by dsimp [k]; linarith
    obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' huI.2
      (hcont.mono (Icc_subset_Icc_left huI.1)) (show k ∈ Icc (L b) (L u) from ⟨hkb.le, hku.le⟩)
    have huz : u < z := hz.1.lt_of_ne (fun e => hku.ne (by rw [← e] at heq; exact heq.symm))
    have hsafe (t) (ht : t ∈ Icc z b) : L t < r := by
      by_contra! h
      have hmem : t ∈ bad := ⟨⟨huI.1.trans (huz.le.trans ht.1), ht.2⟩, h⟩
      exact not_lt_of_ge (hu.2 hmem) (huz.trans_le ht.1)
    have h := hcontrol z ⟨huI.1.trans hz.1, hz.2⟩ hsafe
    rw [heq] at h
    dsimp [k] at h
    linarith
  exact fun s hs => hcontrol _ hs (fun t ht => hsafe t ⟨hs.1.trans ht.1, ht.2⟩)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

private local instance : IsManifold ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- A genuine smooth-slab first-exit theorem. If 2 times the terminal
length fits inside the radius R of the controlled moving balls, then the
whole path remains inside those balls and its length at every earlier time
is at most twice its terminal length. No containment of the earlier path is
assumed, and its speed may vanish. -/
theorem path_stays_in_backward_moving_balls {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    {a T K R : ℝ} (hK : 0 < K) (htime : 9 * K * (T - a) ≤ Real.log 2)
    (hcar : Icc a T ⊆ D.carrier) (hreg : Ioo a T ⊆ D.regular)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ)
    (hbuffer : 2 * Variation.arcLength (S.base.metric T) γ 0 1 < R)
    (hRm : ∀ u ∈ Icc a T, ∀ x ∈ riemannianBallOf (S.base.metric u) (γ 0) R,
      Real.sqrt (normSq0S (S.base.metric u) x 4 (S.base.rm04 u x)) ≤ K)
    {s : ℝ} (hs : s ∈ Icc a T) :
    Variation.arcLength (S.base.metric s) γ 0 1 ≤
      2 * Variation.arcLength (S.base.metric T) γ 0 1 ∧
      MapsTo γ (Icc 0 1) (riemannianBallOf (S.base.metric s) (γ 0) R) := by
  let L := fun s => Variation.arcLength (S.base.metric s) γ 0 1
  have hnonneg : 0 ≤ L T := arcLength_nonneg _ zero_le_one
  have hR : 0 < R := by dsimp only [L] at hnonneg; linarith
  have hcont : ContinuousOn L (Icc a T) := by
    have hv := MFDerivAlongCurve.continuous_tangentMap_unitLift (I := ThreeModel) (M := M)
      (γ := γ) (by norm_num) hγ
    exact Variation.continuousOn_arcLength_of_continuous_tangentLift isCompact_Icc
      zero_le_one S.base.metric hS.smoothMetric.metricTensor_cont id continuousOn_id hcar
      (fun _ => γ) ((hv.comp continuous_snd).continuousOn)
  have hmap (u) (hL : L u < R) :
      MapsTo γ (Icc 0 1) (riemannianBallOf (S.base.metric u) (γ 0) R) := by
    intro v hv
    have hdist := riemannianEDistOf_le_arcLength (S.base.metric u) hv.1 hγ.contMDiffOn
    have hint := Geodesic.speedSqrt_integrableOn_Icc_of_C1 (S.base.metric u)
      zero_le_one hγ.contMDiffOn
    have hint' := hint
    rw [← uIcc_of_le zero_le_one] at hint'
    have hlen := Variation.arcLength_mono_interval (S.base.metric u) γ (a := 0)
      (c := 0) le_rfl hv.1 hv.2 hint'.intervalIntegrable
    exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (hlen.trans_lt hL))
  have hcontrol (v) (hv : v ∈ Icc a T) (hpass : ∀ t ∈ Icc v T, L t < R) : L v ≤ 2 * L T := by
    have hm : ∀ z ∈ Icc (0:ℝ) 1, ∀ w : TangentSpace ThreeModel (γ z),
        (S.base.metric v).inner (γ z) w w ≤ 4 * (S.base.metric T).inner (γ z) w w := by
      intro z hz w
      have hcurv (u) (hu : u ∈ Icc v T) := (Real.sqrt_le_iff.mp
        (hRm u ⟨hv.1.trans hu.1, hu.2⟩ _ (hmap u (hpass u hu) hz))).2
      have h := (metric_inner_exp_bounds_of_curvature_bound S hS
        ((Icc_subset_Icc_left hv.1).trans hcar) ((Ioo_subset_Ioo_left hv.1).trans hreg)
        _ hcurv (left_mem_Icc.mpr hv.2) (right_mem_Icc.mpr hv.2) w).2
      have hexp : Real.exp (2 * (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 *
          Real.sqrt (K ^ 2) * |v - T|) ≤ 4 := by
        rw [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace], Real.sqrt_sq hK.le,
          abs_of_nonpos (sub_nonpos.mpr hv.2)]
        have hlog : Real.log 2 + Real.log 2 = Real.log 4 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        rw [← Real.exp_log (by norm_num : (0:ℝ) < 4), Real.exp_le_exp, ← hlog]
        norm_num only [Nat.cast_ofNat]
        nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hv.1)]
      exact h.trans (mul_le_mul_of_nonneg_right hexp (metric_inner_self_nonneg _ _ _))
    have h := VolumeComparison.arcLength_le_sqrt_mul_arcLength_of_inner_le_along
      (S.base.metric T) (S.base.metric v) (by norm_num : (0:ℝ) ≤ 4) zero_le_one hγ.contMDiffOn hm
    norm_num at h
    exact h
  have h := no_first_exit_for_lengths hcont (by linarith : L T ≤ 2 * L T) hbuffer hcontrol s hs
  exact ⟨h, hmap s (h.trans_lt hbuffer)⟩

end DifferentialGeometry.PDE.RicciFlow.ThickBackward

end

end

section

/-! # Derivatives up to the final slice of a regular late-time ball

Use the time-dependent Hamilton–Ivey estimate to turn scalar control into a
curvature-operator bound. The local Shi theorem on a terminal ball then gives
uniform scale-correct estimates through the final time. The region may be an
open smooth part of a surgery history. Compactness of the indicated closed
ball suffices.
-/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.ThickBackward

open CheegerGromovCompactness Geometry.Curvature Geometry.Riemannian Tensor0SBundle
open Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- A scalar bound at radius ρ, with at least ρ² in the pinching parameter,
controls the actual norm of the covariant Riemann tensor. -/
theorem curvature_norm_at_radius_of_pinching (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) {a ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hold : ρ ^ 2 ≤ a)
    (hpin : InFixedHamiltonIveyRegion g a x) (hscalar : metricScalarAt g x ≤ B / ρ ^ 2) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (B / 2 + max B (Real.exp 4)) / ρ ^ 2 := by
  have hr := sqrt_normSq0S_le_of_fixedHamiltonIveyRegion g x (sq_pos_of_pos hρ) hold
    hpin hscalar
  rw [max_eq_left (div_nonneg hB (sq_nonneg ρ)), max_div_div_right (sq_nonneg ρ)] at hr
  convert hr using 1
  ring

private theorem curvDerivNormSq_zero_rm (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) : curvDerivNormSq 0 g x = normSq0S g x 4 (metricRm04At g x) := by
  have h0 : curvCovDeriv g 0 = metricRm04 g := rfl
  rw [curvDerivNormSq, h0, metricRm04_apply]

/-- The constant for a curvature derivative depends on the normalized
cylinder, the scalar bound and the derivative order. The same constant works
at all radii, centers and terminal times. -/
def shiConstantAtRadius (θ b B : ℝ) (m : ℕ) : ℝ :=
  let K := 2 * Real.sqrt 3 * (B / 2 + max B (Real.exp 4))
  shiLocalUniformBound 3 m (K * (θ / 4))
    ((b / (4 * Real.exp (9 * K * θ))) * Real.sqrt K /
      (4 * Real.exp (9 * K * (θ / 4)))) * K / Real.sqrt (θ / 4) ^ m

variable [SigmaCompactSpace M]

/-- From scalar control and time-dependent pinching on a true smooth Ricci
flow over a closed terminal ball, bound every covariant derivative of Rm on
its inner quarter over the later half of the slab, including the terminal
slice. The bound has the physical dimensions ρ⁻⁽ᵐ⁺²⁾. -/
theorem shi_derivatives_to_terminal_time_of_scalar_and_pinching {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S) (p : M)
    {T ρ θ b B a₀ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hb : 0 < b) (hB : 0 ≤ B)
    (hold : ρ ^ 2 ≤ a₀ + (T - θ * ρ ^ 2))
    (hcarrier : Icc (T - θ * ρ ^ 2) T ⊆ D.carrier)
    (hregular : Ioo (T - θ * ρ ^ 2) T ⊆ D.regular)
    (hcompact : IsCompact (riemannianClosedBallOf (S.base.metric T) p (b * ρ)))
    (hpin : ∀ t ∈ Icc (T - θ * ρ ^ 2) T,
      ∀ x ∈ riemannianClosedBallOf (S.base.metric T) p (b * ρ),
        InFixedHamiltonIveyRegion (S.base.metric t) (a₀ + t) x)
    (hscalar : ∀ t ∈ Icc (T - θ * ρ ^ 2) T,
      ∀ x ∈ riemannianClosedBallOf (S.base.metric T) p (b * ρ),
        metricScalarAt (S.base.metric t) x ≤ B / ρ ^ 2)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc (T - (θ / 2) * ρ ^ 2) T)
    {x : M} (hx : x ∈ riemannianClosedBallOf (S.base.metric T) p ((b / 4) * ρ)) :
    curvDerivNorm m (S.base.metric t) x ≤ shiConstantAtRadius θ b B m / ρ ^ (m + 2) := by
  let Q := (ρ ^ 2)⁻¹
  let K := 2 * Real.sqrt 3 * (B / 2 + max B (Real.exp 4))
  have hQ : 0 < Q := inv_pos.mpr (sq_pos_of_pos hρ)
  have hK : 0 < K := by
    dsimp only [K]
    have h := (Real.exp_pos 4).trans_le (le_max_right B _)
    positivity
  have hsqrt : Real.sqrt Q = ρ⁻¹ := by
    rw [show Q = (ρ ^ 2)⁻¹ by rfl, Real.sqrt_inv, Real.sqrt_sq hρ.le]
  have hqdiv (a : ℝ) : a / Q = a * ρ ^ 2 := by simp [Q, div_eq_mul_inv]
  have hrdiv (a : ℝ) : a / Real.sqrt Q = a * ρ := by rw [hsqrt, div_inv_eq_mul]
  have hcurv (u) (hu : u ∈ Icc (T - θ / Q) T) (y)
      (hy : y ∈ riemannianClosedBallOf (S.base.metric T) p (b / Real.sqrt Q)) :
      curvDerivNormSq 0 (S.base.metric u) y ≤ (K * Q) ^ 2 := by
    rw [hqdiv] at hu
    rw [hrdiv] at hy
    have hnorm := curvature_norm_at_radius_of_pinching (S.base.metric u) y hρ hB
      (hold.trans (by linarith [hu.1])) (hpin u hu y hy) (hscalar u hu y hy)
    rw [curvDerivNormSq_zero_rm]
    exact (Real.sqrt_le_iff.mp (by simpa only [div_eq_mul_inv, K, Q] using hnorm)).2
  let S₀ := S.parabolicClosedWindow T Q θ hQ hθ.le
  have hshi := (shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball S hS hQ hθ hK hb
    (by simpa only [hqdiv] using hcarrier) (by simpa only [hqdiv] using hregular) p
    (by simpa only [hrdiv] using hcompact) hcurv).2.2.2
  let s := (t - T) * Q
  have htime : s ∈ Icc (-(θ / 2)) 0 := by
    dsimp only [s]
    constructor
    · apply (le_mul_inv_iff₀ (sq_pos_of_pos hρ)).mpr
      linarith [ht.1]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hQ.le
  have hrecover : T + s / Q = t := by
    rw [show s = (t - T) * Q by rfl, mul_div_cancel_right₀ _ hQ.ne']
    ring
  have hx₀ : x ∈ riemannianClosedBallOf (S₀.base.metric 0) p (b / 4) := by
    change x ∈ riemannianClosedBallOf ((S.parabolicClosedWindow T Q θ hQ hθ.le).base.metric 0) p _
    rw [SolutionOn.parabolicClosedWindow_metric_zero]
    have he := riemannianClosedBallOf_scaleMetric Q hQ (S.base.metric T) p ((b / 4) * ρ)
    rw [hsqrt, show ρ⁻¹ * ((b / 4) * ρ) = b / 4 by field_simp] at he
    rwa [he]
  have hh := hshi m s htime x hx₀
  change curvDerivNorm m (scaleMetric Q hQ (S.base.metric (T + s / Q))) x ≤ _ at hh
  rw [hrecover, curvDerivNorm_scaleMetric] at hh
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  rw [hdim] at hh
  norm_num only [Nat.cast_ofNat, Nat.reducePow, show (3:ℝ)^2 = 9 by norm_num] at hh
  have hfinal := (div_le_iff₀ (mul_pos hQ (pow_pos (Real.sqrt_pos.mpr hQ) m))).mp hh
  have hpower : Q * Real.sqrt Q ^ m = (ρ ^ (m + 2))⁻¹ := by
    rw [hsqrt, inv_pow, show Q = (ρ ^ 2)⁻¹ by rfl, ← mul_inv, pow_add]
    ring
  rw [hpower] at hfinal
  exact hfinal

end DifferentialGeometry.PDE.RicciFlow.ThickBackward

end

end
