/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.HeatKernel.RegularExhaustionPointEvaluation
import RicciFlow.MeasureTheory.Function.LpPositivity

/-!
# A nonnegative smooth spatial kernel for the exhaustion heat operator

The half-time Riesz rows construct one symmetric nonnegative kernel. It is
jointly continuous in both spatial variables, smooth in each row, and represents
the actual exhaustion heat operator by integration against every L² input.
Strict positivity and conservation of mass are not conclusions of this module.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionSmoothHeat_add (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (F : L2) :
    regularExhaustionSmoothHeat I g (t + s) (add_pos ht hs) F =
      regularExhaustionSmoothHeat I g t ht (regularExhaustionHeatSemigroup I g s F) := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hsem : regularExhaustionHeatSemigroup I g (t + s) F =
      regularExhaustionHeatSemigroup I g t (regularExhaustionHeatSemigroup I g s F) :=
    congrArg (fun T => T F) ((regularExhaustionHeatSemigroup I g).apply_add t s ht.le hs.le)
  have h1 := regularExhaustionSmoothHeat_ae I g (t + s) (add_pos ht hs) F
  rw [hsem] at h1
  have heq := Measure.eq_of_ae_eq
    (h1.trans (regularExhaustionSmoothHeat_ae I g t ht
      (regularExhaustionHeatSemigroup I g s F)).symm)
    (regularExhaustionSmoothHeat I g (t + s) (add_pos ht hs) F).contMDiff.continuous
    (regularExhaustionSmoothHeat I g t ht
      (regularExhaustionHeatSemigroup I g s F)).contMDiff.continuous
  exact DFunLike.coe_injective heq

theorem regularExhaustionSmoothHeat_nonneg (t : ℝ) (ht : 0 < t) (F : L2)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) (x : M) :
    0 ≤ regularExhaustionSmoothHeat I g t ht F x := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have ha : ∀ᵐ y ∂μ, 0 ≤ regularExhaustionSmoothHeat I g t ht F y := by
    filter_upwards [regularExhaustionSmoothHeat_ae I g t ht F,
      regularExhaustionHeatSemigroup_nonneg I g t ht.le F hF] with y hy hn
    exact hy ▸ hn
  have heq := Measure.eq_of_ae_eq (ha.mono fun y hy => min_eq_right hy)
    ((regularExhaustionSmoothHeat I g t ht F).contMDiff.continuous.min continuous_const)
    continuous_const
  exact min_eq_right_iff.mp (congrFun heq x)

theorem regularExhaustionHeatRow_nonneg (t : ℝ) (ht : 0 < t) (x : M) :
    ∀ᵐ y ∂riemannianVolumeMeasure I M g, 0 ≤ regularExhaustionHeatRow I g t ht x y := by
  apply MeasureTheory.L2.ae_nonneg_of_inner_nonneg
  intro F hF
  rw [regularExhaustionHeatRow_inner]
  exact regularExhaustionSmoothHeat_nonneg I g t ht F hF x

def regularExhaustionHeatKernel (t : ℝ) (ht : 0 < t) : M × M → ℝ := fun xy =>
  inner ℝ (regularExhaustionHeatRow I g (t / 2) (half_pos ht) xy.1)
    (regularExhaustionHeatRow I g (t / 2) (half_pos ht) xy.2)

theorem regularExhaustionHeatKernel_continuous (t : ℝ) (ht : 0 < t) :
    Continuous (regularExhaustionHeatKernel I g t ht) :=
  ((regularExhaustionHeatRow_continuous I g (t / 2) (half_pos ht)).comp continuous_fst).inner
    ((regularExhaustionHeatRow_continuous I g (t / 2) (half_pos ht)).comp continuous_snd)

theorem regularExhaustionHeatKernel_symmetric (t : ℝ) (ht : 0 < t) (x y : M) :
    regularExhaustionHeatKernel I g t ht (x, y) = regularExhaustionHeatKernel I g t ht (y, x) :=
  real_inner_comm _ _

theorem regularExhaustionHeatKernel_nonneg (t : ℝ) (ht : 0 < t) (x y : M) :
    0 ≤ regularExhaustionHeatKernel I g t ht (x, y) := by
  change 0 ≤ inner ℝ (regularExhaustionHeatRow I g (t / 2) (half_pos ht) x)
    (regularExhaustionHeatRow I g (t / 2) (half_pos ht) y)
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [regularExhaustionHeatRow_nonneg I g (t / 2) (half_pos ht) x,
    regularExhaustionHeatRow_nonneg I g (t / 2) (half_pos ht) y] with z hx hy
  change 0 ≤ inner ℝ (regularExhaustionHeatRow I g (t / 2) (half_pos ht) x z)
    (regularExhaustionHeatRow I g (t / 2) (half_pos ht) y z)
  simpa only [RCLike.inner_apply, conj_trivial] using mul_nonneg hy hx

theorem regularExhaustionHeatKernel_row_smooth (t : ℝ) (ht : 0 < t) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => regularExhaustionHeatKernel I g t ht (x, y)) := by
  have heq : (fun y => regularExhaustionHeatKernel I g t ht (x, y)) =
      regularExhaustionSmoothHeat I g (t / 2) (half_pos ht)
        (regularExhaustionHeatRow I g (t / 2) (half_pos ht) x) := by
    funext y
    exact (real_inner_comm _ _).trans (regularExhaustionHeatRow_inner I g _ _ y _)
  rw [heq]
  exact (regularExhaustionSmoothHeat I g (t / 2) (half_pos ht) _).contMDiff

theorem regularExhaustionHeatKernel_row_ae (t : ℝ) (ht : 0 < t) (x : M) :
    (fun y => regularExhaustionHeatKernel I g t ht (x, y)) =ᵐ[riemannianVolumeMeasure I M g]
      regularExhaustionHeatSemigroup I g (t / 2)
        (regularExhaustionHeatRow I g (t / 2) (half_pos ht) x) := by
  have heq : (fun y => regularExhaustionHeatKernel I g t ht (x, y)) =
      regularExhaustionSmoothHeat I g (t / 2) (half_pos ht)
        (regularExhaustionHeatRow I g (t / 2) (half_pos ht) x) := by
    funext y
    exact (real_inner_comm _ _).trans (regularExhaustionHeatRow_inner I g _ _ y _)
  rw [heq]
  exact regularExhaustionSmoothHeat_ae I g (t / 2) (half_pos ht) _

theorem regularExhaustionHeatKernel_integral (t : ℝ) (ht : 0 < t) (F : L2) (x : M) :
    (∫ y, regularExhaustionHeatKernel I g t ht (x, y) * F y ∂riemannianVolumeMeasure I M g) =
      regularExhaustionSmoothHeat I g t ht F x := by
  let s := t / 2
  have hs : 0 < s := half_pos ht
  let p := regularExhaustionHeatRow I g s hs x
  let S := regularExhaustionHeatSemigroup I g
  have hi : (∫ y, regularExhaustionHeatKernel I g t ht (x, y) * F y
      ∂riemannianVolumeMeasure I M g) = inner ℝ (S s p) F := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [regularExhaustionHeatKernel_row_ae I g t ht x] with y hy
    rw [hy]
    change S s p y * F y = inner ℝ (S s p y) (F y)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hi, regularExhaustionHeatSemigroup_inner I g s hs.le, regularExhaustionHeatRow_inner]
  have heq := congrArg (fun f : C^∞⟮I, M; ℝ⟯ => f x)
    (regularExhaustionSmoothHeat_add I g s s hs hs F)
  simpa only [show s + s = t from add_halves t] using heq.symm
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
