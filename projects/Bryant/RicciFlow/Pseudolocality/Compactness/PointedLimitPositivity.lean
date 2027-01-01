/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedSmoothLimit
import RicciFlow.Geometry.Flow.RicciFlow.BackwardPositivity

/-! # Strict positivity of the same original pointed density limit -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
namespace ClosedPointedFlowLimit

omit [I.Boundaryless] in
/-- A common positive lower bound at the actual original basepoints passes to
the same global pointed limit. The lower bound may depend on backward time. -/
theorem limit_basepoint_lower_bound (L : ClosedPointedFlowLimit X g T hT)
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) (φ : ℕ → ℕ) (v : ℝ × L.space.M → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun n z => u (L.subseq (φ n)) z.1 (L.maps.map (φ n) z.2))
      v atTop (Ioo 0 T ×ˢ univ))
    (lower : ℝ → ℝ)
    (hlower : ∀ i t, t ∈ Ioo 0 T → lower t ≤ u i t (X.obj i).basepoint) :
    ∀ t ∈ Ioo 0 T, lower t ≤ v (t, L.space.basepoint) := by
  intro t ht
  have hh := hlim.tendsto_at (a := (t, L.space.basepoint)) ⟨ht, mem_univ L.space.basepoint⟩
  apply ge_of_tendsto hh
  exact Filter.Eventually.of_forall fun n => by
    simpa only [PointedRiemannianConvergenceMaps.map, L.maps.basepoint_map] using
      hlower (L.subseq (φ n)) t ht

/-- On a connected actual pointed Ricci limit, global curvature bounds on each
working slab spread positive basepoint values to strict positivity everywhere.
No total-mass or terminal-kernel property of the limit is required. -/
theorem positive_density_limit_of_base_values (L : ClosedPointedFlowLimit X g T hT)
    (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
          metricScalarAt (L.flow (-t)) x * v (t, x)) t)
    (hv0 : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 ≤ v z)
    (hbase : ∀ t ∈ Ioo 0 T, 0 < v (t, L.space.basepoint))
    (hcurv : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ R : ℝ,
      ∀ t ∈ Icc a b, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R) :
    ∀ t ∈ Ioo 0 T, ∀ x : L.space.M, 0 < v (t, x) := by
  have : ConnectedSpace L.space.M := L.connected
  let S : SolutionOn (I := I) (M := L.space.M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.flow }
  let Dr := RealTimeInterval.openInterval 0 T (T / 2) ⟨by linarith, by linarith⟩
  have hheat : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) 0) (fun r x => -S.scalar (0 - r) x)
      (fun t x => v (t, x)) := by
    refine ⟨hv, hv.continuousOn, ?_, ?_⟩
    · intro t ht
      exact hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨ht, mem_univ x⟩)
    · intro t ht x
      change HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (0 - t))) (L.flow (0 - t)) (fun y => v (t, y)) x +
          -metricScalarAt (L.flow (0 - t)) x * v (t, x)) t
      rw [zero_sub, neg_mul, ← sub_eq_add_neg]
      exact heq t ht x
  intro t ht x
  have ha : 0 < t / 2 := by linarith [ht.1]
  have hat : t / 2 < t := by linarith [ht.1]
  obtain ⟨R, hR⟩ := hcurv (t / 2) t ha hat ht.2
  have hJ : Icc (t / 2) t ⊆ Dr.regular := by
    intro s hs
    exact ⟨ha.trans_le hs.1, hs.2.trans_lt ht.2⟩
  have hreg : ∀ s ∈ Icc (t / 2) t,
      0 - s ∈ (RealTimeInterval.closed (-T) 0 (by linarith)).regular := by
    intro s hs
    change -T < 0 - s ∧ 0 - s < 0
    have hh := hJ hs
    constructor <;> linarith [hh.1, hh.2]
  exact RicciFlow.Geometry.Flow.backward_heat_positive_later_of_nonzero S L.solution 0
    (fun t x => v (t, x)) hheat hat hJ hreg
    (fun s hs x => by simpa only [S, zero_sub] using hR s hs x)
    (fun s hs x => hv0 (s, x) ⟨hJ hs, mem_univ x⟩)
    (ne_of_gt (hbase (t / 2) ⟨ha, hat.trans ht.2⟩)) x

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
