/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernel

/-!
# Positive-time continuity and convolution for the exhaustion heat kernel

The actual L² Riesz rows evolve by the same heat semigroup. This yields joint
continuity in positive time and both spatial variables, identifies the kernel
rows with their L² classes, and proves the two-time convolution identity with
integrability. No strict positivity or mass-one assertion is used.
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

theorem regularExhaustionHeatRow_evolution (a b : Ioi (0 : ℝ))
    (hab : (a : ℝ) ≤ b) (x : M) :
    regularExhaustionHeatRow I g b b.property x =
      regularExhaustionHeatSemigroup I g ((b : ℝ) - a)
        (regularExhaustionHeatRow I g a a.property x) := by
  apply ext_inner_right ℝ
  intro F
  rw [regularExhaustionHeatSemigroup_inner I g ((b : ℝ) - a) (sub_nonneg.mpr hab)]
  erw [regularExhaustionHeatRow_inner, regularExhaustionHeatRow_inner]
  have hsem : regularExhaustionHeatSemigroup I g b F =
      regularExhaustionHeatSemigroup I g a
        (regularExhaustionHeatSemigroup I g ((b : ℝ) - a) F) := by
    have heq : (b : ℝ) = (a : ℝ) + ((b : ℝ) - a) := by ring
    conv_lhs => rw [heq]
    exact congrArg (fun T => T F)
      ((regularExhaustionHeatSemigroup I g).apply_add _ _ a.property.le (sub_nonneg.mpr hab))
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hb := regularExhaustionSmoothHeat_ae I g b b.property F
  rw [hsem] at hb
  exact congrFun (Measure.eq_of_ae_eq
    (hb.trans (regularExhaustionSmoothHeat_ae I g a a.property
      (regularExhaustionHeatSemigroup I g ((b : ℝ) - a) F)).symm)
    (regularExhaustionSmoothHeat I g b b.property F).contMDiff.continuous
    (regularExhaustionSmoothHeat I g a a.property _).contMDiff.continuous) x

theorem regularExhaustionHeatRow_time_continuous :
    Continuous (fun tx : Ioi (0 : ℝ) × M =>
      regularExhaustionHeatRow I g tx.1 tx.1.property tx.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  let a : Ioi (0 : ℝ) :=
    ⟨(t : ℝ) / 2, by
      change 0 < (t : ℝ) / 2
      exact half_pos (show 0 < (t : ℝ) from t.property)⟩
  have hat : (a : ℝ) < t := half_lt_self t.property
  have htime : Continuous (fun tx : Ioi (0 : ℝ) × M => (tx.1 : ℝ) - a) :=
    (continuous_subtype_val.comp continuous_fst).sub continuous_const
  have hdata : Continuous (fun tx : Ioi (0 : ℝ) × M =>
      regularExhaustionHeatRow I g a a.property tx.2) :=
    (regularExhaustionHeatRow_continuous I g a a.property).comp continuous_snd
  have hlocal : ContinuousAt
      (fun tx : Ioi (0 : ℝ) × M => regularExhaustionHeatSemigroup I g ((tx.1 : ℝ) - a)
        (regularExhaustionHeatRow I g a a.property tx.2)) (t, x) := by
    have hS : ContinuousAt (fun tv : ℝ × L2 => regularExhaustionHeatSemigroup I g tv.1 tv.2)
        ((t : ℝ) - a, regularExhaustionHeatRow I g a a.property x) :=
      (regularExhaustionHeatSemigroup I g).continuousOn_uncurry.continuousAt
        (prod_mem_nhds (Ici_mem_nhds (sub_pos.mpr hat)) Filter.univ_mem)
    exact hS.comp_of_eq (htime.continuousAt.prodMk hdata.continuousAt) rfl
  apply hlocal.congr_of_eventuallyEq
  have htlarge : ∀ᶠ tx : Ioi (0 : ℝ) × M in 𝓝 (t, x), (a : ℝ) < tx.1 :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hat)
  filter_upwards [htlarge] with tx htx
  exact regularExhaustionHeatRow_evolution I g a tx.1 htx.le tx.2

theorem regularExhaustionHeatKernel_time_continuous :
    Continuous (fun txy : Ioi (0 : ℝ) × (M × M) =>
      regularExhaustionHeatKernel I g txy.1 txy.1.property txy.2) := by
  let half : Ioi (0 : ℝ) → Ioi (0 : ℝ) := fun t =>
    ⟨(t : ℝ) / 2, by
      change 0 < (t : ℝ) / 2
      exact half_pos (show 0 < (t : ℝ) from t.property)⟩
  have hhalf : Continuous half := (continuous_subtype_val.div_const 2).subtype_mk _
  let q : Ioi (0 : ℝ) × M → L2 := fun tx =>
    regularExhaustionHeatRow I g tx.1 tx.1.property tx.2
  have hq : Continuous q := regularExhaustionHeatRow_time_continuous I g
  have hleft : Continuous (fun txy : Ioi (0 : ℝ) × (M × M) => (half txy.1, txy.2.1)) :=
    (hhalf.comp continuous_fst).prodMk continuous_snd.fst
  have hright : Continuous (fun txy : Ioi (0 : ℝ) × (M × M) => (half txy.1, txy.2.2)) :=
    (hhalf.comp continuous_fst).prodMk continuous_snd.snd
  change Continuous (fun txy : Ioi (0 : ℝ) × (M × M) =>
    inner ℝ (q (half txy.1, txy.2.1)) (q (half txy.1, txy.2.2)))
  exact (hq.comp hleft).inner (hq.comp hright)

theorem regularExhaustionHeatKernel_ae_row (t : ℝ) (ht : 0 < t) (x : M) :
    (fun y => regularExhaustionHeatKernel I g t ht (x, y)) =ᵐ[riemannianVolumeMeasure I M g]
      regularExhaustionHeatRow I g t ht x := by
  have hevol := regularExhaustionHeatRow_evolution I g
    ⟨t / 2, half_pos ht⟩ ⟨t, ht⟩ ((half_le_self_iff).mpr ht.le) x
  have hsub : t - t / 2 = t / 2 := by ring
  simp only [hsub] at hevol
  exact (regularExhaustionHeatKernel_row_ae I g t ht x).trans
    (EventuallyEq.of_eq (congrArg (fun f : L2 => (f : M → ℝ)) hevol.symm))

theorem regularExhaustionHeatKernel_product_integrable
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : M) :
    Integrable (fun z => regularExhaustionHeatKernel I g t ht (x, z) *
      regularExhaustionHeatKernel I g s hs (z, y)) (riemannianVolumeMeasure I M g) := by
  have htLp : MemLp (fun z => regularExhaustionHeatKernel I g t ht (x, z)) 2
      (riemannianVolumeMeasure I M g) :=
    (memLp_congr_ae (regularExhaustionHeatKernel_ae_row I g t ht x)).mpr (Lp.memLp _)
  have hsLp : MemLp (fun z => regularExhaustionHeatKernel I g s hs (z, y)) 2
      (riemannianVolumeMeasure I M g) := by
    have h := (memLp_congr_ae (regularExhaustionHeatKernel_ae_row I g s hs y)).mpr (Lp.memLp _)
    simpa only [regularExhaustionHeatKernel_symmetric I g s hs] using h
  exact htLp.integrable_mul hsLp

theorem regularExhaustionHeatKernel_convolution
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x y : M) :
    regularExhaustionHeatKernel I g (t + s) (add_pos ht hs) (x, y) =
      ∫ z, regularExhaustionHeatKernel I g t ht (x, z) *
        regularExhaustionHeatKernel I g s hs (z, y) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hevol := regularExhaustionHeatRow_evolution I g ⟨t, ht⟩ ⟨t + s, add_pos ht hs⟩
    (le_add_of_nonneg_right hs.le) x
  have hsub : t + s - t = s := by ring
  simp only [hsub] at hevol
  have ha := regularExhaustionHeatKernel_ae_row I g (t + s) (add_pos ht hs) x
  rw [hevol] at ha
  have heq := Measure.eq_of_ae_eq
    (ha.trans (regularExhaustionSmoothHeat_ae I g s hs (regularExhaustionHeatRow I g t ht x)).symm)
    (regularExhaustionHeatKernel_row_smooth I g (t + s) (add_pos ht hs) x).continuous
    (regularExhaustionSmoothHeat I g s hs
      (regularExhaustionHeatRow I g t ht x)).contMDiff.continuous
  rw [congrFun heq y, ← regularExhaustionHeatKernel_integral I g s hs]
  apply integral_congr_ae
  filter_upwards [regularExhaustionHeatKernel_ae_row I g t ht x] with z hz
  rw [hz, regularExhaustionHeatKernel_symmetric I g s hs y z]
  ring
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
