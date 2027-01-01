/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionPointwiseBound
import RicciFlow.Analysis.Parabolic.RegularExhaustionLocalOffDiagonal

/-!
# Pointwise Gaussian decay for separated L2 initial data

The actual local mean-value estimate and localized Davies-Gaffney bound give
pointwise decay with factor `exp(-r^2/(4b))` on the inner cylinder. The initial
L2 data are supported almost everywhere in a set at intrinsic distance at
least r from the target half-ball. The estimate uses the same exhaustion
semigroup and its exact smooth representative. It does not assert a full
pointwise Gaussian estimate for the heat kernel itself.
-/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

variable [ConnectedSpace M] [T2Space (TangentBundle I M)]
theorem regularExhaustionHeatFunction_pointwise_offDiagonal
    (hg : RiemannianMetricComplete g) (hm : 1 ≤ m) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-(m : ℝ)))
    (S₀ : Set M) {r : ℝ} (hr : 0 ≤ r)
    (hsep : ∀ x ∈ S₀, ∀ y ∈ riemannianBallOf g o (1 / 2),
      ENNReal.ofReal r ≤ riemannianEDistOf g x y)
    (F : L2) (hFs : ∀ᵐ x ∂riemannianVolumeMeasure I M g, F x ≠ 0 → x ∈ S₀)
    {a τ b : ℝ} (ha : 0 < a) (haτ : a < τ) (hτb : τ ≤ b) :
    ∀ t ∈ Ioo τ b, ∀ x ∈ riemannianBallOf g o (1 / 4),
      |regularExhaustionHeatFunction I g t F x| ≤ Real.exp (-(r ^ 2) / (4 * b)) *
        localRicciNormedMoserBoundFactor g o a τ 2 *
        ((b - a) * ‖F‖ ^ 2) ^ (1 / (2 : ℝ)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let u := fun t x => regularExhaustionHeatFunction I g t |F| x
  let S := riemannianBallOf g o (1 / 2)
  have hdim : Module.finrank ℝ (MorseModel (m + 1)) = m + 1 := by
    simp only [MorseModel, Module.finrank_pi, Fintype.card_fin]
  let : NeZero (Module.finrank ℝ (MorseModel (m + 1))) := ⟨by omega⟩
  have hab : a ≤ b := haτ.le.trans hτb
  have hF : ∀ᵐ x ∂μ, 0 ≤ |F| x := by
    filter_upwards [Lp.coeFn_abs F] with x hx
    rw [hx]; exact abs_nonneg _
  have hFas : ∀ᵐ x ∂μ, |F| x ≠ 0 → x ∈ S₀ := by
    filter_upwards [Lp.coeFn_abs F, hFs] with x hx hxs
    rw [hx]
    exact fun h => hxs (abs_ne_zero.mp h)
  have hu0 (s : ℝ) (hs : 0 < s) (x : M) : 0 ≤ u s x :=
    regularExhaustionHeatFunction_nonneg I g s hs |F| hF x
  have hu := regularExhaustionHeatFunction_joint_smooth I g |F|
  have hmean := local_ricci_normed_nonnegative_heat_mean_value g hg (by omega) o
    (by simpa only [hdim, Nat.add_sub_cancel] using hRic) isOpen_Ioi hu hu0
    haτ hτb (by norm_num : (2 : ℝ) ≤ 2) (fun t ht => ha.trans_le ht.1) (by
      intro s hs x
      have hs0 := ha.trans_le hs.1
      have he := (regularExhaustionHeatFunction_hasDerivAt I g s hs0 |F| x).deriv
      exact he.le.trans_eq (laplacian_levi_eq g
        (regularExhaustionHeatFunction I g s |F|).contMDiff x).symm)
  simp only [Real.rpow_two] at hmean
  have hT : IsCompact (riemannianClosedBallOf g o (1 / 2)) := hg.closedEBall_isCompact o (1 / 2)
  have hprod : Integrable (fun z : ℝ × M => u z.1 z.2 ^ 2)
      ((volume.restrict (Ioc a b)).prod (μ.restrict S)) := by
    rw [Measure.prod_restrict]
    exact (((hu.pow 2).continuousOn.mono (fun z hz =>
      ⟨ha.trans_le hz.1.1, trivial⟩)).integrableOn_compact (isCompact_Icc.prod hT)).mono_set
      (fun z hz => ⟨⟨hz.1.1.le, hz.1.2⟩,
        (show riemannianEDistOf g o z.2 < ENNReal.ofReal (1 / (2 : ℝ)) from hz.2).le⟩)
  have hInt : IntervalIntegrable (fun s => ∫ x in S, u s x ^ 2 ∂μ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hprod.integral_prod_left
  have hmass : (∫ s in a..b, ∫ x in S, u s x ^ 2 ∂μ) ≤
      (b - a) * (Real.exp (-(r ^ 2) / (2 * b)) * ‖F‖ ^ 2) := by
    have H := intervalIntegral.integral_mono_on hab hInt intervalIntegrable_const (fun s hs => by
      have hs0 := ha.trans_le hs.1
      have hb0 := ha.trans_le hab
      have hS : MeasurableSet S :=
        (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
      have hl := regularExhaustionHeat_local_sq_offDiagonal I g S₀ S hS hr hs0 hsep |F| hFas
      have hexp : -(r ^ 2) / (2 * s) ≤ -(r ^ 2) / (2 * b) := by
        apply (div_le_div_iff₀ (by positivity : 0 < 2 * s) (by positivity : 0 < 2 * b)).mpr
        have h := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg r)
        nlinarith only [h]
      exact hl.trans (by simpa only [norm_abs_eq_norm] using
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (sq_nonneg ‖|F|‖)))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using H
  have hmass0 : 0 ≤ ∫ s in a..b, ∫ x in S, u s x ^ 2 ∂μ :=
    intervalIntegral.integral_nonneg hab fun _ _ => integral_nonneg fun _ => sq_nonneg _
  intro t ht x hx
  apply (regularExhaustionHeatFunction_abs_le I g t (ha.trans (haτ.trans ht.1)) F x).trans
  have hfinal := (hmean t ht x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hmass0 hmass (by norm_num)) (Real.exp_pos _).le)
  have hroot : ((b - a) * (Real.exp (-(r ^ 2) / (2 * b)) * ‖F‖ ^ 2)) ^ (1 / (2 : ℝ)) =
      Real.exp (-(r ^ 2) / (4 * b)) * ((b - a) * ‖F‖ ^ 2) ^ (1 / (2 : ℝ)) := by
    calc
      _ = (Real.exp (-(r ^ 2) / (2 * b)) * ((b - a) * ‖F‖ ^ 2)) ^ (1 / (2 : ℝ)) := by
        congr 1
        ring
      _ = Real.exp (-(r ^ 2) / (2 * b)) ^ (1 / (2 : ℝ)) *
          ((b - a) * ‖F‖ ^ 2) ^ (1 / (2 : ℝ)) :=
        Real.mul_rpow (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _))
      _ = _ := by
        rw [← Real.exp_mul]
        congr 2
        ring
  rw [hroot] at hfinal
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hfinal

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
