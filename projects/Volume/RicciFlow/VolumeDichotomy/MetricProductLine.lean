/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.MetricProductBusemann

/-! # Genuine metric product lines and their canonical Busemann coordinate -/
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy
variable {Y : Type*} [MetricSpace Y]

/-- The actual vertical line in the L² metric product is distance preserving. -/
theorem withLp_prod_line_isometry (y₀ : Y) :
    Isometry (fun r : ℝ => WithLp.toLp 2 (y₀,r)) := by
  apply Isometry.of_dist_eq
  intro s t
  have h := withLp_prod_dist_sq (WithLp.toLp 2 (y₀,s)) (WithLp.toLp 2 (y₀,t))
  change dist (WithLp.toLp 2 (y₀,s)) (WithLp.toLp 2 (y₀,t)) ^ 2 =
    dist y₀ y₀ ^ 2 + dist s t ^ 2 at h
  rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h
  nlinarith [dist_nonneg (x := WithLp.toLp 2 (y₀,s)) (y := WithLp.toLp 2 (y₀,t)),
    dist_nonneg (x := s) (y := t)]

/-- Exact product distances to the translated line give minus the real
coordinate as their Busemann limit. -/
theorem tendsto_productLine_dist_sub_nat (y₀ : Y) (p : WithLp 2 (Y × ℝ)) :
    Tendsto (fun n : ℕ => dist (WithLp.toLp 2 (y₀,(n:ℝ))) p-(n:ℝ)) atTop
      (𝓝 (-p.ofLp.2)) := by
  apply tendsto_distance_sub_nat_of_pythagorean
    (fun n : ℕ => dist (WithLp.toLp 2 (y₀,(n:ℝ))) p) (dist y₀ p.ofLp.1) p.ofLp.2
    (fun _ => dist_nonneg)
  intro n
  have h := withLp_prod_dist_sq (WithLp.toLp 2 (y₀,(n:ℝ))) p
  change dist (WithLp.toLp 2 (y₀,(n:ℝ))) p ^ 2 =
    dist y₀ p.ofLp.1 ^ 2 + dist (n:ℝ) p.ofLp.2 ^ 2 at h
  simpa only [Real.dist_eq,sq_abs] using h
end RicciFlow.VolumeDichotomy
