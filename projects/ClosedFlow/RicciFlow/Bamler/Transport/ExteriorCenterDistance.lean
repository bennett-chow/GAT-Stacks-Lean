/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.CenterEnclosure
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood

/-! # Gaussian tails outside the actual original transport neighborhood

The geometric lower distance bound uses
only original-kernel contraction and the actual old-time Hn-center. It does
not assume transport containment or any ordinary curvature comparison.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Transport
section Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- Outside an admitted original P-star ball, an actual microscopic center
is at least half of the outer radius away at the tested old time. -/
theorem distance_center_ge_half_radius_of_not_mem_kernelParabolicNeighborhood
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t s ρ L : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun u => (g u).inner x v v) r)
    (hρ : 0 < ρ) (hL : 2 * Real.sqrt (2 * Hn (Module.finrank ℝ E)) + 2 ≤ L)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (hage : t - s ≤ 2 * ρ ^ 2)
    (href : a ≤ t - (L * ρ) ^ 2) (q w z : M)
    (hw : IsHnCenter g K q t s w)
    (hout : (z, s) ∉ kernelParabolicNeighborhood hK (q, t)
      ⟨L * ρ, mul_nonneg (by linarith [Real.sqrt_nonneg (2 * Hn (Module.finrank ℝ E))]) hρ.le⟩
      ⟨(L * ρ) ^ 2, sq_nonneg _⟩ ⟨(L * ρ) ^ 2, sq_nonneg _⟩) :
    L * ρ / 2 ≤ (riemannianEDistOf (g s) w z).toReal := by
  let n := Module.finrank ℝ E
  let p : SlabPoint M a b := (q, ⟨t, has.trans hst.le, htb⟩)
  let u : Icc a b := ⟨s, has, hst.le.trans htb⟩
  have hL2 : 2 ≤ L := by linarith only [hL, Real.sqrt_nonneg (2 * Hn n)]
  have hLsq : 2 ≤ L ^ 2 := by nlinarith only [hL2, sq_nonneg (L - 1)]
  have hscaled := mul_le_mul_of_nonneg_right hLsq (sq_nonneg ρ)
  have hrefs : t - (L * ρ) ^ 2 ≤ s := by nlinarith only [hage, hscaled]
  have hcost : L * ρ ≤ distanceAt g K hK p (z, u) href
      (hrefs.trans hst.le) hrefs := by
    apply le_of_not_gt
    intro hh
    apply hout
    refine ⟨href, htb, hrefs, hst.le.trans htb, ?_, ?_⟩
    · linarith only [hst, sq_nonneg (L * ρ)]
    · exact hh
  have hcontract := distanceAt_mono g K hK hg hSR p (z, u) href hrefs hst.le le_rfl
  have hcenter := distanceAt_le_center_dist_add hK p (z, u) has hst.le le_rfl
    hw (isHnCenter_self g K z s)
  simp only [p, u, sub_self, mul_zero, Real.sqrt_zero, add_zero] at hcenter
  have hroot : Real.sqrt (Hn n * (t - s)) ≤ Real.sqrt (2 * Hn n) * ρ := by
    calc
      _ ≤ Real.sqrt ((2 * Hn n) * ρ ^ 2) := Real.sqrt_le_sqrt (by
        have hh := mul_le_mul_of_nonneg_left hage (Hn_pos n).le
        nlinarith only [hh])
      _ = _ := by rw [Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Hn_pos n).le),
        Real.sqrt_sq hρ.le]
  have hhalf : Real.sqrt (2 * Hn n) * ρ ≤ L * ρ / 2 := by
    have hh := mul_le_mul_of_nonneg_right hL hρ.le
    nlinarith only [hh, hρ]
  have hh := hcost.trans hcontract
  linarith only [hh, hcenter, hroot, hhalf]
end Geometry
end RicciFlow.Bamler.Transport
