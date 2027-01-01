/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferMoments
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Identification of a local kernel limit by minimal mass one

Dirichlet comparison supplies domination by the minimal kernel. Exhaustion and
local convergence of approximating probability masses give total mass at most
one for the candidate limit. These two facts identify the limit without any
assumed global tightness of the approximations.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Local convergence of masses on an exhaustion bounds the entire candidate
limit by one. The approximations may live on another carrier, and their
comparison sets may vary with the inner approximation. -/
theorem kernel_local_limit_mass_le_one
    (ν : Measure X) (νbar : ℕ → Measure Y) [∀ j, IsProbabilityMeasure (νbar j)]
    (K : ℕ → Set X) (hmono : Monotone K) (hexhaust : ⋃ n, K n = univ)
    (images : ℕ → ℕ → Set Y)
    (hlocal : ∀ n, Tendsto (fun j => νbar j (images n j)) atTop (𝓝 (ν (K n)))) :
    ν univ ≤ 1 := by
  have hK (n : ℕ) : ν (K n) ≤ 1 := by
    apply le_of_tendsto (hlocal n)
    exact Eventually.of_forall fun j => (measure_mono (subset_univ _)).trans_eq
      (measure_univ : νbar j univ = 1)
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hexhaust] at ht
  exact le_of_tendsto ht (Eventually.of_forall hK)

/-- Once Dirichlet comparison has proved domination by a stochastic minimal
kernel, every local probability-kernel limit is exactly that minimal kernel.
No uniform tightness of the approximating carrier is a premise. -/
theorem kernel_local_limit_eq_minimal_probability
    (μ ν : Measure X) [IsProbabilityMeasure μ]
    (νbar : ℕ → Measure Y) [∀ j, IsProbabilityMeasure (νbar j)]
    (K : ℕ → Set X) (hmono : Monotone K) (hexhaust : ⋃ n, K n = univ)
    (images : ℕ → ℕ → Set Y)
    (hlocal : ∀ n, Tendsto (fun j => νbar j (images n j)) atTop (𝓝 (ν (K n))))
    (hDirichlet : μ ≤ ν) : ν = μ := by
  exact (probability_eq_of_domination_and_mass_le_one μ ν hDirichlet
    (kernel_local_limit_mass_le_one ν νbar K hmono hexhaust images hlocal)).symm

end RicciFlow.VolumeDichotomy
