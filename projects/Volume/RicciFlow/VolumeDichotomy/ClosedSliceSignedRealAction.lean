/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedBoundedOrbitInCompleteSlice
import RicciFlow.VolumeDichotomy.ClosedLineAmbientEndpoint

/-! # The actual signed action on an open regular slice -/
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The unit gradient on an open piece of the four-dimensional slice generates
a global action if every trajectory has ambient closure in the same piece.
The signed height increases by the action parameter for both time directions. -/
theorem closedSlice_signed_real_action_of_ambient_orbit_closure {I : Set ℝ}
    (F : MetricFlow.{u} I) (t : I) (V : Opens (SliceManifold F t 4)) (w : V → ℝ)
    (sw : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w) :
    let g' := (SliceManifold.metric F t 4).restrictOpen V
    let m (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    (∀ x, normGradSqFun g' w x = 1) →
    (∀ (γ : ℝ → V) (J : Set ℝ), IsOpen J → IsPreconnected J →
      IsMIntegralCurveOn γ (gradientFun g' w) J → ∀ q ∈ J, closure ((m ∘ γ) '' J) ⊆ range m) →
    ∃ φ : ℝ → V → V, ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ a b x, φ a (φ b x) = φ (a+b) x) ∧
      (∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g' w)) ∧
      (∀ a x, w (φ a x) = w x + a) := by
  intro g' m unit close
  have embed : Topology.IsEmbedding m := (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := F) t.2 (by decide : 4 ≠ 0)).isEmbedding.comp
      V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  have short (x y : V) : edist (m x) (m y) ≤ riemannianEDistOf g' x y :=
    (SliceManifold.edist_toSlice_le_riemannianEDistOf t.2 x.val y.val).trans
      (riemannianEDistOf_le_restrictOpen _ V x y)
  let v := gradientFun g' w
  have sv : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun x => (⟨x,v x⟩ : TangentBundle (𝓡 4) V)) := fun x => gradientFun_contMDiffAt g' (sw x)
  have speed (x : V) : Real.sqrt (g'.inner x (v x) (v x)) ≤ ((1 : ℝ≥0) : ℝ) := by
    change Real.sqrt (normGradSqFun g' w x) ≤ 1
    rw [unit x,Real.sqrt_one]
  obtain ⟨φ,sφ,atZero,add,orbits⟩ :=
    exists_smooth_real_action_of_bounded_embedded_orbit_closure g' v sv m embed short 1 speed (by
      intro x T _
      let J := maximalIntegralCurveInterval v x
      let γ := maximalIntegralCurve v x
      have sv1 := sv.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
      have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval sv1.contMDiffAt
      have inside := close γ J isOpen_maximalIntegralCurveInterval
        ordConnected_maximalIntegralCurveInterval.isPreconnected
        (isMIntegralCurveOn_maximalIntegralCurve sv1) 0 h0
      exact (closure_mono (image_mono inter_subset_left)).trans inside)
  refine ⟨φ,sφ,atZero,add,orbits,?_⟩
  intro a x
  let T := |a| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have ha : a ∈ Ioo (-T) T := ⟨by dsimp [T]; linarith [neg_abs_le a],
    by dsimp [T]; linarith [le_abs_self a]⟩
  have aff := closedLine_signed_height_on_gradient_interval g' w sw unit
    h0 (fun b => φ b x) ((orbits x).isMIntegralCurveOn _) a ha
  simpa only [atZero,sub_zero] using aff

end RicciFlow.VolumeDichotomy
