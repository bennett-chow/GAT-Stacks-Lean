/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeC1Chain
import RicciFlow.Analysis.SpecialFunctions.SmoothLevelFlattening
import RicciFlow.MeasureTheory.Function.L2ContractionConvergence

/-!
# Level-set vanishing and strong locality of canonical relaxed slopes

Smooth normal contractions flatten any prescribed real level while converging
to the identity. The C1 chain rule, bounded measurable multiplication, strong
closure and pointwise minimality force the canonical slope to vanish on that
level. Applying this to a difference and using the actual sum and difference
rules proves equality of slopes wherever two finite-energy functions agree.
No finite total measure hypothesis is used.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem minimalRelaxedSlope_eq_zero_on_level {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (c : ℝ) :
    ∀ᵐ x ∂μ, u x = c → minimalRelaxedSlope u hu x = 0 := by
  classical
  let G := minimalRelaxedSlope u hu
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  let ψ (n : ℕ) := Real.levelFlatten c (ε n)
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) :=
    (Real.contDiff_levelFlatten c (ε n)).of_le (by norm_num)
  have hK (n : ℕ) : LipschitzWith 1 (ψ n) := Real.lipschitzWith_levelFlatten c (hε n)
  have h0 (n : ℕ) : ψ n 0 = 0 := Real.levelFlatten_zero c (ε n)
  let α (n : ℕ) (t : ℝ) := |deriv (ψ n) t|
  have hα (n : ℕ) (t : ℝ) : α n t = Real.levelFlattenSlope c (ε n) t := by
    rw [show α n t = |deriv (Real.levelFlatten c (ε n)) t| from rfl,
      (Real.hasDerivAt_levelFlatten c (hε n) t).deriv,
      abs_of_nonneg (Real.levelFlattenSlope_mem_Icc c (hε n) t).1]
  have ha (n : ℕ) : MemLp (fun x => α n (u x)) ∞ μ :=
    memLp_top_of_bound
      ((hψ n).continuous_deriv_one.abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, show α n (u x) = |deriv (ψ n) (u x)| from rfl, abs_abs]
        simpa only [NNReal.coe_one, Real.norm_eq_abs] using
          norm_deriv_le_of_lipschitz (hK n) (x₀ := u x))
  let β (x : X) : ℝ := if u x = c then 0 else 1
  have hβm : Measurable β :=
    Measurable.ite (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable measurable_const)
      measurable_const measurable_const
  have hb : MemLp β ∞ μ := memLp_top_of_bound hβm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by dsimp only [β]; split_ifs <;> norm_num)
  let a (n : ℕ) := (ha n).toLp (fun x => α n (u x))
  let b := hb.toLp β
  have haBound (n : ℕ) : ∀ᵐ x ∂μ, |a n x| ≤ (1 : ℝ≥0) := by
    filter_upwards [(ha n).coeFn_toLp] with x hx
    rw [show a n x = α n (u x) from hx, hα,
      abs_of_nonneg (Real.levelFlattenSlope_mem_Icc c (hε n) (u x)).1]
    exact (Real.levelFlattenSlope_mem_Icc c (hε n) (u x)).2
  have haLim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)) := by
    filter_upwards [countable_iInter_mem.mpr (fun n => (ha n).coeFn_toLp), hb.coeFn_toLp]
      with x he hb'
    have he' (n : ℕ) : a n x = α n (u x) := mem_iInter.mp he n
    simpa only [he', hα, show b x = β x from hb', β, ε] using
      Real.tendsto_levelFlattenSlope c (u x)
  have hrel (n : ℕ) : IsRelaxedSlope μ ((hK n).compLp (h0 n) u) (Lp.mulL2 (a n) G) := by
    obtain ⟨H, hH, he⟩ := (minimalRelaxedSlope_spec u hu).1.exists_C1_chain
      (hψ n) (hK n) (h0 n)
    have heq : H = Lp.mulL2 (a n) G := by
      apply Lp.ext
      filter_upwards [he, Lp.coeFn_mulL2 (a n) G, (ha n).coeFn_toLp] with x hx hy hz
      exact hx.trans (hy.trans (by rw [show a n x = α n (u x) from hz])).symm
    rwa [heq] at hH
  have hfirst := LipschitzWith.tendsto_compLp_of_pointwise_id ψ hK h0
    (fun t => Real.tendsto_levelFlatten c t) u
  have hsecond := Lp.tendsto_mulL2_fixed_of_ae_tendsto a b haBound haLim G
  have hH : IsRelaxedSlope μ u (Lp.mulL2 b G) :=
    (isClosed_relaxedSlopePairs μ).mem_of_tendsto (hfirst.prodMk_nhds hsecond)
      (Eventually.of_forall hrel)
  have hle := (Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le u hu hH)
  have hnonneg := (Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_nonneg u hu)
  filter_upwards [hle, hnonneg, Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_mulL2 b G, hb.coeFn_toLp]
    with x hx hn hz hm hb'
  intro hlevel
  have hb0 : b x = 0 := by rw [show b x = β x from hb']; simp only [β, hlevel, ↓reduceIte]
  rw [hm, hb0, zero_mul] at hx
  exact le_antisymm hx (by simpa only [hz, Pi.zero_apply] using hn)


theorem minimalRelaxedSlope_locality {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    ∀ᵐ x ∂μ, u x = v x → minimalRelaxedSlope u hu x = minimalRelaxedSlope v hv x := by
  let G := minimalRelaxedSlope u hu
  let H := minimalRelaxedSlope v hv
  have hw : cheegerEnergy μ (u - v) ≠ ∞ :=
    ((minimalRelaxedSlope_spec u hu).1.sub (minimalRelaxedSlope_spec v hv).1).cheegerEnergy_ne_top
  let W := minimalRelaxedSlope (u - v) hw
  have huW : IsRelaxedSlope μ u (H + W) := by
    have hh := (minimalRelaxedSlope_spec v hv).1.add (minimalRelaxedSlope_spec (u - v) hw).1
    convert hh using 1
    abel
  have hvW : IsRelaxedSlope μ v (G + W) := by
    have hh := (minimalRelaxedSlope_spec u hu).1.sub (minimalRelaxedSlope_spec (u - v) hw).1
    simpa only [sub_sub_cancel] using hh
  have huLe := (Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le u hu huW)
  have hvLe := (Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le v hv hvW)
  filter_upwards [minimalRelaxedSlope_eq_zero_on_level (u - v) hw 0,
    Lp.coeFn_sub u v, Lp.coeFn_add H W, Lp.coeFn_add G W, huLe, hvLe]
    with x hw0 hsub hHW hGW hu' hv'
  intro heq
  have hwx : W x = 0 := hw0 (by simp only [hsub, Pi.sub_apply, heq, sub_self])
  rw [hHW, Pi.add_apply, hwx, add_zero] at hu'
  rw [hGW, Pi.add_apply, hwx, add_zero] at hv'
  exact le_antisymm hu' hv'

end MeasureTheory
