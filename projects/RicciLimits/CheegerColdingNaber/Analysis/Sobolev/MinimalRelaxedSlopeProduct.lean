/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlopeProduct
import CheegerColdingNaber.Analysis.Sobolev.PointwiseMinimalRelaxedSlope

/-! Minimal slopes of products of bounded relaxed functions. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- The product of two bounded functions in the relaxed domain lies in the
domain, and its constructed minimal slope satisfies the pointwise Leibniz
inequality against any relaxed slopes of the factors. -/
theorem IsRelaxedSlope.exists_minimal_mul_of_bounded {f g u v : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (huv : IsRelaxedSlope μ u v)
    {M N : ℝ≥0} (hf : ∀ᵐ x ∂μ, |f x| ≤ M) (hu : ∀ᵐ x ∂μ, |u x| ≤ N) :
    ∃ w z : Lp ℝ 2 μ, (w =ᵐ[μ] fun x => f x * u x) ∧
      IsMinimalRelaxedSlope μ w z ∧
      ∀ᵐ x ∂μ, z x ≤ |f x| * v x + |u x| * g x := by
  have hfTop : MemLp f ⊤ μ := memLp_top_of_bound (Lp.aestronglyMeasurable _) M
    (by simpa only [Real.norm_eq_abs] using hf)
  have huTop : MemLp u ⊤ μ := memLp_top_of_bound (Lp.aestronglyMeasurable _) N
    (by simpa only [Real.norm_eq_abs] using hu)
  have hwMem : MemLp (fun x => f x * u x) 2 μ := hfTop.fun_mul (Lp.memLp u)
  have hpMem : MemLp (fun x => |f x| * v x) 2 μ := by
    simpa only [Real.norm_eq_abs] using
      (hfTop.norm.fun_mul (Lp.memLp v) : MemLp (fun x => ‖f x‖ * v x) 2 μ)
  have hrMem : MemLp (fun x => |u x| * g x) 2 μ := by
    simpa only [Real.norm_eq_abs] using
      (huTop.norm.fun_mul (Lp.memLp g) : MemLp (fun x => ‖u x‖ * g x) 2 μ)
  have hzMem : MemLp (fun x => |f x| * v x + |u x| * g x) 2 μ := hpMem.add hrMem
  let w : Lp ℝ 2 μ := hwMem.toLp _
  let z : Lp ℝ 2 μ := hzMem.toLp _
  have hrel := hfg.mul_of_bounded huv hf hu w z hwMem.coeFn_toLp hzMem.coeFn_toLp
  obtain ⟨gmin, hgmin, _⟩ := existsUnique_minimal_relaxedSlope μ w ⟨z, hrel⟩
  have hmin : IsMinimalRelaxedSlope μ w gmin := hgmin
  refine ⟨w, gmin, hwMem.coeFn_toLp, hmin, ?_⟩
  filter_upwards [hmin.ae_le hrel, hzMem.coeFn_toLp] with x hx hy
  exact hx.trans_eq hy
end MeasureTheory
