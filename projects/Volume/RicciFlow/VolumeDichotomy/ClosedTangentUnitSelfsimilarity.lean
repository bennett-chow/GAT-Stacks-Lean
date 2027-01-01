/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarScales
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarKernel

/-! # Unit-scale almost-selfsimilarity of actual closed tangent rows -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A good radius gives genuine unit-scale almost-selfsimilarity on each
admitted rescaled integer slab containing the full test. Its native density,
entropy anchor, and pole are those used by the ordinary closed presentation. -/
theorem rowAlmostSelfsimilar.unit_on_integer_slab (i : ℕ) {b ε r : ℝ} (x : N)
    (hs : P.rowAlmostSelfsimilar i b x ε r) (n : ℕ)
    (hw : MapsTo (fun s : ℝ => b + s / (r⁻¹ ^ 2)) (closedPoleSlab n 0 (le_refl 0)).carrier
      (closedPoleSlab (P.depth i) h hh).carrier)
    (hband : Icc (splittingStart 0 ε 1) 0 ⊆ (closedPoleSlab n 0 (le_refl 0)).carrier) :
    let c := r⁻¹ ^ 2
    let hc := sq_pos_of_pos (inv_pos.mpr hs.radius_pos)
    let G := rescaledMetricFamily (P.metric i) c hc b
    let hG := closed_rescaled_ricciFlowOn (P.metric i) (P.ricciFlow i) c hc b n hw
    let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab n 0 (le_refl 0)) :=
      { base.metric := G }
    IsAlmostSelfsimilar S (heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth)
      0 ε 1 x := by
  intro c hc G hG S'
  let J := closedPoleSlab (P.depth i) h hh
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J := { base.metric := P.metric i }
  let K := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc (P.ricciFlow i).locallySmooth
  have hstart : splittingStart b ε r ≤ b := by
    exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr hs.epsilon_pos.le) (sq_nonneg _))
  have hbm := hs.time_domain (right_mem_Icc.mpr hstart)
  have hlow := (hs.time_domain (left_mem_Icc.mpr hstart)).1
  have ha : -((P.depth i : ℝ)+1) < h := by
    linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
  let hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
    (P.ricciFlow i).locallySmooth _ (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le
  have hres := IsAlmostSelfsimilar.rescaled (S := S) (K := K) hs hK hlow hbm.2 hc b hbm
  have hr : Real.sqrt c * r = 1 := by
    rw [show c = r⁻¹ ^ 2 from rfl, Real.sqrt_sq (inv_nonneg.mpr hs.radius_pos.le),
      inv_mul_cancel₀ hs.radius_pos.ne']
  rw [sub_self, mul_zero, hr] at hres
  apply closedTangent_selfsimilar_of_same_pole_rows (parabolicSolution S b c hc hbm) S' rfl
    hres hband
  intro s hs' y
  have hzero := hband ⟨hs'.1.trans hs'.2.le, le_rfl⟩
  exact closedTangent_rescaled_native_kernel_eq (P.metric i) (P.ricciFlow i) c hc b n hw
    (hband ⟨hs'.1, hs'.2.le⟩) hzero hs'.2 x y

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
