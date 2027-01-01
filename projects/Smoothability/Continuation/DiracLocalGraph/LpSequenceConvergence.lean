import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Convert original representative L2 error limits to actual Lp-class convergence. -/
namespace Smoothability.DiracLocalGraph
open MeasureTheory Filter
open scoped Topology
variable {α X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  {μ : Measure X} {l : Filter α}

/-- The genuine toLp classes converge when the ordinary L2 error against the original limit does. -/
theorem tendsto_toLp_of_eLpNorm_sub (u : α → X → V) (hu : ∀ a, MemLp (u a) 2 μ)
    (U : Lp V 2 μ)
    (h : Tendsto (fun a => eLpNorm (fun x => u a x - U x) 2 μ) l (𝓝 0)) :
    Tendsto (fun a => (hu a).toLp (u a)) l (𝓝 U) := by
  simpa only [Lp.toLp_coeFn] using
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu U (Lp.memLp U)).mpr h

/-- A genuine Lp-class limit makes the same original sequence Cauchy. -/
theorem cauchySeq_toLp_of_eLpNorm_sub (u : ℕ → X → V) (hu : ∀ n, MemLp (u n) 2 μ)
    (U : Lp V 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x => u n x - U x) 2 μ) atTop (𝓝 0)) :
    CauchySeq (fun n => (hu n).toLp (u n)) :=
  (tendsto_toLp_of_eLpNorm_sub u hu U h).cauchySeq
end Smoothability.DiracLocalGraph
