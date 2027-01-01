/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OpenUpperInputs
import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison

/-! # Directional estimate for the actual terminal chart -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [ConnectedSpace G] [SigmaCompactSpace G]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.Geometry.Metric

omit [ConnectedSpace G] [SigmaCompactSpace G] in
/-- The terminal squared speed of every parallel translate of the
coordinate chord is bounded using the intrinsic endpoint distance.
The chart need not be unitary at the center. -/
theorem terminal_chord (g : SmoothRiemannianMetric II G) (x : G)
    {Y : Type} [MetricSpace Y] (b : G → Y)
    (hb : ∀ y z, riemannianEDistOf g y z = edist (b y) (b z))
    {C : ℝ} (hC : 1 < C) :
    let c := chartAt E x
    ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ U ⊆ c.source ∧
      ∀ y ∈ U, ∀ z ∈ U, ∀ u ∈ c '' U,
        initialChartMetric g x (c z - c y) u ≤ (C ^ 2 * dist (b y) (b z)) ^ 2 := by
  intro c
  let : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional II
  let e := trivializationAt E (TangentSpace II) x
  obtain ⟨V, hx, sub, comp⟩ := exists_open_riemannianEDistOf_comparison g x hC
  obtain ⟨W, hw, ho, hxw⟩ := mem_nhds_iff.mp (eventually_tangent_transport_le g x hC)
  refine ⟨(V : Set G) ∩ W, V.isOpen.inter ho, ⟨hx, hxw⟩, fun _ a => sub a.1, ?_⟩
  rintro y hy z hz _ ⟨p, hp, rfl⟩
  let v := c z - c y
  let w := e.symmL ℝ x v
  have hv : e.continuousLinearMapAt ℝ x w = v :=
    e.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' x) v
  have hdist : ENNReal.ofReal (Real.sqrt (g.inner x w w)) ≤
      ENNReal.ofReal C * riemannianEDistOf g y z := (comp y hy.1 z hz.1).1
  rw [hb, edist_dist, ← ENNReal.ofReal_mul (by linarith : 0 ≤ C)] at hdist
  have hl := ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith : 0 ≤ C) dist_nonneg) |>.mp hdist
  have hu := (hw hp.2).2.2 w
  rw [hv] at hu
  have hd : mfderiv II II c.symm (c p) = e.symmL ℝ p := by
    rw [TangentBundle.symmL_trivializationAt (sub hp.1)]
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    rfl
  change g.inner (c.symm (c p)) (mfderiv II II c.symm (c p) v)
    (mfderiv II II c.symm (c p) v) ≤ _
  rw [hd, c.left_inv (sub hp.1)]
  have ht : Real.sqrt (g.inner p (e.symmL ℝ p v) (e.symmL ℝ p v)) ≤
      C ^ 2 * dist (b y) (b z) := by
    rw [sq, mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hl (by linarith))
  exact (Real.sqrt_le_iff.mp ht).2

end MMPCheck.Projective
end
