import Continuation.DiracH2Upper.CompactCoefficientLp

/-! Selected literal donor declarations. Exact fixed Git ranges, hashes,
accepted API reuse and source-only status are recorded in source-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.CompactCoefficientLpLimit
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {d : ℕ} {V W T : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Multiplication by a fixed continuous compact matrix coefficient preserves
L2 convergence along any filter. No uniform bound is supplied as input. -/
theorem tendsto_eLpNorm_compact_coefficient_apply
    {a : E → V →L[ℝ] W} (ha : Continuous a) (hc : HasCompactSupport a)
    {l : Filter T} {u : T → E → V} {u₀ : E → V}
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (fun x => u t x - u₀ x) volume)
    (hlim : Tendsto (fun t => eLpNorm (fun x => u t x - u₀ x) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a x (u t x) - a x (u₀ x)) 2 volume)
      l (𝓝 0) := by
  obtain ⟨C, hC⟩ := ha.bounded_above_of_compact_support hc
  have hbound : ∀ᶠ t in l,
      eLpNorm (fun x => a x (u t x - u₀ x)) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (fun x => u t x - u₀ x) 2 volume := by
    filter_upwards [hmeas] with t ht
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂
        ht ha.aestronglyMeasurable)
    exact Eventually.of_forall fun x => ((a x).le_opNorm (u t x - u₀ x)).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hscaled := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
    (Or.inr (by simp))
  have hweighted : Tendsto (fun t => eLpNorm (fun x => a x (u t x - u₀ x)) 2 volume)
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hscaled) (Eventually.of_forall fun _ => bot_le) hbound
  simpa only [map_sub] using hweighted

/-- Actual ordinary L2 families need no extra measurability premise. -/
theorem tendsto_eLpNorm_compact_coefficient_apply_Lp
    {a : E → V →L[ℝ] W} (ha : Continuous a) (hc : HasCompactSupport a)
    {l : Filter T} {u : T → Lp V 2 (volume : Measure E)} {u₀ : Lp V 2 (volume : Measure E)}
    (hlim : Tendsto (fun t => eLpNorm (fun x => u t x - u₀ x) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a x (u t x) - a x (u₀ x)) 2 volume)
      l (𝓝 0) := by
  exact tendsto_eLpNorm_compact_coefficient_apply ha hc
    (Eventually.of_forall fun t => ((Lp.memLp (u t)).sub (Lp.memLp u₀)).aestronglyMeasurable)
    hlim

end IndexTheory.Index.CompactCoefficientLpLimit
