/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SectionChart
import RicciFlow.Analysis.Elliptic.ResolvedJacobian

/-! # The two volume forms in one chart -/

open Metric Set Filter
open scoped Topology

namespace MeasureTheory

variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
  {u : Z → ℝ} {ρ : ι → Z → ℝ} {a : ι → ℝ}
  {d : ℕ} {φ : (Fin d → ℂ) → Z} {α : Fin d → ℝ}

/-- Combine the unit coefficient of each squared norm with the
nonvanishing factors in the adapted volume. -/
theorem IsDivisorChart.jacobian {J : (Fin d → ℂ) → ℝ} {b : Fin d → ℕ}
    (chart : IsDivisorChart ρ a φ α) (data : HasDivisorWeights u ρ a)
    (diff : HasResolvedMinors J b) :
    IsJacobianChart (sectionVolume u ρ a 0 ∘ φ) J α (fun i => b i) := by
  obtain ⟨w, U, cw, pw, cu, pu, eq⟩ := chart.split data
  obtain ⟨v, cv, pv, hj⟩ := diff.volume
  let K := closedBall (0 : Fin d → ℂ) 1
  have zt : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have c : ContinuousOn (fun z => U (z, 0)) K :=
    cu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz, zt⟩)
  refine ⟨1, fun z => U (z, 0) * ∏ i, w i z ^ α i, v, fun _ _ => 1, c.mul
    (continuousOn_finsetProd _ fun i _ => (cw i).rpow_const fun z hz =>
      Or.inl (pw i z hz).ne'), cv, fun _ => continuousOn_const, ?_, ?_⟩
  · exact fun z hz => ⟨mul_pos (pu _ ⟨hz, zt⟩) (Finset.prod_pos fun i _ =>
      Real.rpow_pos_of_pos (pw i z hz) _), pv z hz, 0, one_ne_zero⟩
  filter_upwards [hj, ae_polydisk_area] with z h nz
  have mem : z ∈ K := by
    rw [show K = closedBall 0 1 from rfl, mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (nz i).2.le
  refine ⟨?_, by simpa using h⟩
  rw [Function.comp_apply, eq z mem 0 zt, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_zero, Real.mul_rpow (pw i z mem).le (sq_nonneg _),
    Real.rpow_mul (norm_nonneg _), Real.rpow_two]

end MeasureTheory
