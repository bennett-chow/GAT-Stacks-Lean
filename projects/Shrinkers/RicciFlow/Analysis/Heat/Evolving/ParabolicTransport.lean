/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall

/-! # Transport bounds from actual P-star membership and disjointness -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two points in the same actual P-star neighborhood have common-time
transport distance less than twice its spatial radius at every earlier
valid time. The factor two retains both center-to-point costs. -/
theorem wassersteinOne_lt_two_mul_of_mem_kernelParabolicNeighborhood
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b w : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    {o x y : M × ℝ} {A Tm Tp : ℝ≥0}
    (hx : x ∈ kernelParabolicNeighborhood hK o A Tm Tp)
    (hy : y ∈ kernelParabolicNeighborhood hK o A Tm Tp)
    (hw : w ∈ Icc a (o.2 - Tm)) :
    let htx := kernelParabolicNeighborhood_time_bounds hK hx
    let hty := kernelParabolicNeighborhood_time_bounds hK hy
    (riemannianWassersteinOne (g w)
      (conjugateKernelProbability g K hK hw.1 (hw.2.trans htx.2.2.1) htx.2.2.2.1 x.1)
      (conjugateKernelProbability g K hK hw.1 (hw.2.trans hty.2.2.1) hty.2.2.2.1 y.1)).toReal
        < 2 * (A : ℝ) := by
  dsimp only
  obtain ⟨_, hob, hxlow, hxb, _, hxcost⟩ := hx
  obtain ⟨_, _, hylow, hyb, _, hycost⟩ := hy
  have hbo : o.2 - Tm ≤ o.2 := sub_le_self _ Tm.coe_nonneg
  have hox := (hK.wassersteinOne_two_poles_toReal_mono hg hw.1 hw.2 hbo hob hxlow hxb
    (fun t ht => hSR t ⟨hw.1.trans_lt ht.1, ht.2.trans_le (hbo.trans hob)⟩)
    o.1 x.1).trans_lt hxcost
  have hoy := (hK.wassersteinOne_two_poles_toReal_mono hg hw.1 hw.2 hbo hob hylow hyb
    (fun t ht => hSR t ⟨hw.1.trans_lt ht.1, ht.2.trans_le (hbo.trans hob)⟩)
    o.1 y.1).trans_lt hycost
  rw [riemannianWassersteinOne_comm] at hox
  have htri := riemannianWassersteinOne_toReal_triangle (g w)
    (conjugateKernelProbability g K hK hw.1 (hw.2.trans hxlow) hxb x.1)
    (conjugateKernelProbability g K hK hw.1 (hw.2.trans hbo) hob o.1)
    (conjugateKernelProbability g K hK hw.1 (hw.2.trans hylow) hyb y.1)
  linarith only [htri, hox, hoy]

/-- Disjoint actual P-star balls force transport separation at any later
common comparison time, provided the second pole remains in the first
time window. The ball centers and base times are explicitly valid. -/
theorem radius_le_wassersteinOne_of_disjoint_kernelParabolicBalls
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ s ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g s) p v v ≤ deriv (fun u => (g u).inner p v v) s)
    (x y : M × ℝ) (r : ℝ≥0) (hr : 0 < r)
    (hxb : x.2 ≤ b) (hyb : y.2 ≤ b)
    (hbase : a ≤ x.2 - (r ^ 2 : ℝ≥0)) (hybase : a ≤ y.2 - (r ^ 2 : ℝ≥0))
    (hupper : y.2 ≤ x.2 + (r ^ 2 : ℝ≥0))
    (ht : t ∈ Icc (x.2 - (r ^ 2 : ℝ≥0)) (min x.2 y.2))
    (hdis : Disjoint (kernelParabolicBall hK x r) (kernelParabolicBall hK y r)) :
    (r : ℝ) ≤ (riemannianWassersteinOne (g t)
      (conjugateKernelProbability g K hK (hbase.trans ht.1) (ht.2.trans (min_le_left _ _))
        hxb x.1)
      (conjugateKernelProbability g K hK (hbase.trans ht.1) (ht.2.trans (min_le_right _ _))
        hyb y.1)).toReal := by
  have hlow : x.2 - (r ^ 2 : ℝ≥0) ≤ y.2 := ht.1.trans (ht.2.trans (min_le_right _ _))
  have hsep : (r : ℝ) ≤ (riemannianWassersteinOne (g (x.2 - (r ^ 2 : ℝ≥0)))
      (conjugateKernelProbability g K hK hbase (sub_le_self _ (r ^ 2).coe_nonneg) hxb x.1)
      (conjugateKernelProbability g K hK hbase hlow hyb y.1)).toReal := by
    apply le_of_not_gt
    intro hc
    exact disjoint_left.mp hdis ⟨hbase, hxb, hlow, hyb, hupper, hc⟩
      (mem_kernelParabolicBall_self hK y r hyb hybase hr)
  exact hsep.trans (hK.wassersteinOne_two_poles_toReal_mono hg hbase ht.1
    (ht.2.trans (min_le_left _ _)) hxb (ht.2.trans (min_le_right _ _)) hyb
    (fun s hs => hSR s ⟨hbase.trans_lt hs.1,
      hs.2.trans_le ((ht.2.trans (min_le_left _ _)).trans hxb)⟩) x.1 y.1)

end RicciFlow.Analysis.Heat.Evolving
