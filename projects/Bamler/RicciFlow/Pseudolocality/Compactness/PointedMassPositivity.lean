/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import RicciFlow.Geometry.Flow.RicciFlow.BackwardPositivity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

/-!
# Positivity of the same pointed density from its preserved mass

Mass one at an earlier positive backward time supplies a nonzero point.
The actual reflected conjugate-heat equation propagates positivity to
every point at the chosen later backward time. The density is unchanged.
Global curvature control on interior windows remains an explicit geometric
input; neither completeness nor a basepoint lower bound is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Pseudolocality.Compactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

namespace ClosedPointedFlowLimit

/-- Preserved unit mass makes the same nonnegative smooth conjugate-heat
density strictly positive at every interior backward time. Its actual flow
has a global curvature bound on each working interior window. No basepoint
value, bound on the density, or new extraction is required. -/
theorem positive_density_limit_of_mass_one
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
          metricScalarAt (L.flow (-t)) x * v (t, x)) t)
    (hv0 : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 ≤ v z)
    (hmass : ∀ t ∈ Ioo 0 T,
      ∫⁻ y, ENNReal.ofReal (v (t, y))
        ∂riemannianVolumeMeasure I L.space.M (L.flow (-t)) = 1)
    (hcurv : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ R : ℝ,
      ∀ t ∈ Icc a b, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R) :
    ∀ t ∈ Ioo 0 T, ∀ x : L.space.M, 0 < v (t, x) := by
  classical
  let : ConnectedSpace L.space.M := L.connected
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
  obtain ⟨c, hc⟩ : ∃ c : L.space.M, v (t / 2, c) ≠ 0 := by
    by_contra! hz
    have hm := hmass (t / 2) ⟨ha, hat.trans ht.2⟩
    have hzero : (∫⁻ y, ENNReal.ofReal (v (t / 2, y))
        ∂riemannianVolumeMeasure I L.space.M (L.flow (-(t / 2)))) = 0 := by
      simp only [hz, ENNReal.ofReal_zero, lintegral_zero]
    exact zero_ne_one (hzero.symm.trans hm)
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
    (fun s hs y => by simpa only [S, zero_sub] using hR s hs y)
    (fun s hs y => hv0 (s, y) ⟨hJ hs, mem_univ y⟩) hc x

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
