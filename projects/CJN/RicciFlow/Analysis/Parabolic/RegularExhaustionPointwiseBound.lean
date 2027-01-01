/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RicciMeanValueModelChange
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernelPositivity
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Quantitative point evaluation of actual exhaustion heat evolution

The same canonical heat function is nonnegative on nonnegative L2 data and
dominates its signed version after taking absolute values of the data.
Its global square integral contracts. The geometric mean-value theorem gives
an explicit L2-to-pointwise estimate, with the actual local volume factor.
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

theorem regularExhaustionHeatFunction_nonneg (t : ℝ) (ht : 0 < t) (F : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) (x : M) :
    0 ≤ regularExhaustionHeatFunction I g t F x := by
  rw [regularExhaustionHeatFunction_pos I g t ht, ← regularExhaustionHeatKernel_integral]
  apply integral_nonneg_of_ae
  filter_upwards [hF] with y hy
  exact mul_nonneg (regularExhaustionHeatKernel_nonneg I g t ht x y) hy

theorem regularExhaustionHeatFunction_abs_le (t : ℝ) (ht : 0 < t) (F : L2) (x : M) :
    |regularExhaustionHeatFunction I g t F x| ≤ regularExhaustionHeatFunction I g t |F| x := by
  rw [regularExhaustionHeatFunction_pos I g t ht, regularExhaustionHeatFunction_pos I g t ht,
    ← regularExhaustionHeatKernel_integral, ← regularExhaustionHeatKernel_integral]
  apply abs_integral_le_integral_abs.trans_eq
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_abs F] with y hy
  simp only [abs_mul, abs_of_nonneg (regularExhaustionHeatKernel_nonneg I g t ht x y), hy]

theorem regularExhaustionHeatFunction_sq_integral_le (t : ℝ) (ht : 0 < t) (F : L2) :
    Integrable (fun x => regularExhaustionHeatFunction I g t F x ^ 2)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, regularExhaustionHeatFunction I g t F x ^ 2
      ∂riemannianVolumeMeasure I M g) ≤ ‖F‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let U := regularExhaustionHeatSemigroup I g t F
  have hae : (fun x => regularExhaustionHeatFunction I g t F x) =ᵐ[μ] U := by
    rw [regularExhaustionHeatFunction_pos I g t ht]
    exact regularExhaustionSmoothHeat_ae I g t ht F
  have hmem : MemLp (fun x => regularExhaustionHeatFunction I g t F x) 2 μ :=
    (memLp_congr_ae hae).mpr (Lp.memLp U)
  refine ⟨(memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem, ?_⟩
  have heq : (∫ x, regularExhaustionHeatFunction I g t F x ^ 2 ∂μ) = inner ℝ U U := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    change regularExhaustionHeatFunction I g t F x ^ 2 = inner ℝ (U x) (U x)
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, pow_two]
  rw [heq, real_inner_self_eq_norm_sq]
  have hnorm : ‖U‖ ≤ ‖F‖ := by
    calc
      ‖U‖ ≤ ‖regularExhaustionHeatSemigroup I g t‖ * ‖F‖ :=
        (regularExhaustionHeatSemigroup I g t).le_opNorm F
      _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right
        (regularExhaustionHeatOperator_norm_le I g t ht.le) (norm_nonneg F)
      _ = ‖F‖ := one_mul _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm

variable [ConnectedSpace M] [T2Space (TangentBundle I M)]
theorem regularExhaustionHeatFunction_pointwise_bound
    (hg : RiemannianMetricComplete g) (hm : 1 ≤ m) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-(m : ℝ)))
    (F : L2) {a τ b : ℝ} (ha : 0 < a) (haτ : a < τ) (hτb : τ ≤ b) :
    ∀ t ∈ Ioo τ b, ∀ x ∈ riemannianBallOf g o (1 / 4),
      |regularExhaustionHeatFunction I g t F x| ≤ localRicciNormedMoserBoundFactor g o a τ 2 *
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
  have hmass : (∫ s in a..b, ∫ x in S, u s x ^ 2 ∂μ) ≤ (b - a) * ‖F‖ ^ 2 := by
    have H := intervalIntegral.integral_mono_on hab hInt intervalIntegrable_const (fun s hs => by
      obtain ⟨hi, hn⟩ := regularExhaustionHeatFunction_sq_integral_le I g s (ha.trans_le hs.1) |F|
      have hl := setIntegral_le_integral (s := S) hi (Eventually.of_forall fun x => sq_nonneg _)
      exact hl.trans (by simpa only [norm_abs_eq_norm] using hn))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using H
  have hmass0 : 0 ≤ ∫ s in a..b, ∫ x in S, u s x ^ 2 ∂μ :=
    intervalIntegral.integral_nonneg hab fun _ _ => integral_nonneg fun _ => sq_nonneg _
  intro t ht x hx
  apply (regularExhaustionHeatFunction_abs_le I g t (ha.trans (haτ.trans ht.1)) F x).trans
  exact (hmean t ht x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hmass0 hmass (by norm_num)) (Real.exp_pos _).le)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
