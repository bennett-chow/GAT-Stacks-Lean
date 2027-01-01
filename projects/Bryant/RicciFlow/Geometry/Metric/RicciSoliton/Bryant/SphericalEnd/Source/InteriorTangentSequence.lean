/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SingularTangentDiagonal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AncientBlowdownCompactness

/-! # Entropy-flat infinitesimal tangents at an interior zero of the original radius -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Bamler.Regularity DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

set_option maxHeartbeats 2000000 in
-- Elaborating the correspondence projections unfolds two nested supported metric-flow families.
/-- Physical realization of a measured infinitesimal tangent, including the pointed entropy and
radius observations on the same original poles. -/
structure InteriorTangentSequence (B : PhysicalSourceSlabs R) (t : ℝ)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  scale : ℕ → ℝ≥0
  [nonzero : ∀ i, NeZero (scale i)]
  diverges : Tendsto (fun i => (scale i : ℝ)) atTop atTop
  time_mem : ∀ i, t ∈ physicalWindow (index i)
  point : ∀ i, (ofConjugateHeatFlowSupport (B.measures (index i))).flow.Slice ⟨t, time_mem i⟩
  entropy : ℝ
  radius_bound : ∀ i : ℕ, curvatureRadius (B.originalSolution (index i)) (point i).val t <
    ENNReal.ofReal (((i : ℝ) + 1) * (scale i : ℝ))⁻¹
  flat : ∀ i : ℕ, ∀ τ ∈ Icc ((i : ℝ)+1)⁻¹ ((i : ℝ)+1),
    |B.interiorNash (index i) t (point i).val (τ/(scale i : ℝ)^2) - entropy| < ((i : ℝ)+1)⁻¹
  correspondence : Correspondence.{u,u} (fun o => (rescaledPairFamily
    (fun i => B.originalPolePast (index i) (time_mem i) (point i)) t Q scale o).flow) (Iic 0)
  complete : ∀ s, CompleteSpace (correspondence.Space s)
  separable : ∀ s, TopologicalSpace.SeparableSpace (correspondence.Space s)
  times_eq : correspondence.times none = Q.times
  converges : ConvergesWithinOnCompacts (rescaledPairFamily
    (fun i => B.originalPolePast (index i) (time_mem i) (point i)) t Q scale) correspondence ∅

/-- A zero of the radius produces an entropy-flat realization of every infinitesimal
tangent, with one negative entropy upper bound for all such poles and tangents. -/
theorem RadiusAtlas.exists_interiorTangentSequence (D : B.RadiusAtlas p) :
    ∃ ε > (0 : ℝ), ∀ (t : (ofConjugateHeatFlowSupport μ).times)
      (x : (ofConjugateHeatFlowSupport μ).flow.Slice t), (t : ℝ) < 0 → D.radius ⟨t, x⟩ = 0 →
      ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), (ofConjugateHeatFlowSupport μ).IsTangentFlowAt t x Q →
      ∃ E : InteriorTangentSequence B t Q, E.entropy ≤ -ε := by
  obtain ⟨ε,hε,h⟩ := D.exists_singular_tangent_diagonal
  refine ⟨ε,hε,?_⟩
  rintro t x ht hz Q ⟨a,ha,hlim,hQ⟩
  obtain ⟨L,σ,κ,ht',y,hL,hσ,hκ,hobs,C,hCc,hCs,hCt,hC⟩ := h t x ht hz Q a hlim hQ
  exact ⟨{ index := σ, strictMono := hσ, scale := fun i => a (κ i), nonzero := fun i => ha _
           diverges := hlim.comp hκ, time_mem := ht', point := y, entropy := L
           radius_bound := fun i => (hobs i).1, flat := fun i => (hobs i).2.2
           correspondence := C, complete := hCc, separable := hCs, times_eq := hCt
           converges := hC }, hL⟩

/-- Existence as well as realization: every zero-radius point has a concentrated tangent with
strictly negative limiting entropy and the terminal variance bound. -/
theorem RadiusAtlas.exists_negative_entropy_tangent (D : B.RadiusAtlas p)
    (t : (ofConjugateHeatFlowSupport μ).times) (x : (ofConjugateHeatFlowSupport μ).flow.Slice t)
    (ht : (t : ℝ) < 0) (hz : D.radius ⟨t, x⟩ = 0) :
    ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), (ofConjugateHeatFlowSupport μ).IsTangentFlowAt t x Q ∧
      Q.flow.IsHConcentrated (bamlerHn 4) ∧
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((bamlerHn 4 : ℝ) * -(v : ℝ))) ∧
      ∃ E : InteriorTangentSequence B t Q, E.entropy < 0 := by
  let a (i : ℕ) : ℝ≥0 := i + 1
  let (i : ℕ) : NeZero (a i) := ⟨(show 0 < (i : ℝ≥0)+1 by positivity).ne'⟩
  obtain ⟨κ,hκ,Q,hH,hV,hq⟩ := SphericalEnd.exists_concentrated_tangent_subsequence
    (ofConjugateHeatFlowSupport μ).flow t (fun _ h => h.trans ht.le)
    (D.setting.hConcentrated none) x a
  have ha : Tendsto (fun i => (a i : ℝ)) atTop atTop := by
    simpa only [a, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  let inst (i : ℕ) : NeZero ((a ∘ κ) i) := inferInstanceAs (NeZero (a (κ i)))
  have hQ : (ofConjugateHeatFlowSupport μ).IsTangentFlowAt t x Q :=
    ⟨a ∘ κ, inst, ha.comp hκ.tendsto_atTop,
      isTangentFlowAlong_iff.mpr hq⟩
  obtain ⟨ε,hε,hr⟩ := D.exists_interiorTangentSequence
  obtain ⟨E,hL⟩ := hr t x ht hz Q hQ
  exact ⟨Q,hQ,hH,hV,E,hL.trans_lt (neg_neg_of_pos hε)⟩

end BryantBlueprint.PhysicalSourceSlabs
