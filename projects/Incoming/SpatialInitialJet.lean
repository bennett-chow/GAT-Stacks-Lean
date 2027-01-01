/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialJetInputs
import SpatialLineHessian

/-! # Starting the local Hölder estimates from the actual line trace -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open ContinuousLinearMap
open private bounded_to_half from RicciFlow.Geometry.Flow.RicciFlow.NativePotentialTrace
open private jet_contract from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets

omit [FiniteDimensional ℂ E] in
private theorem zero_jet {V : Set E} (cv : Convex ℝ V) {B : ℝ} (hb : 0 ≤ B)
    (u : E → ℝ) (sm : ∀ z ∈ V, ContDiffAt ℝ ∞ u z)
    (size : ∀ z ∈ V, |u z| ≤ B) (der : ∀ z ∈ V, ∀ v : E, ‖v‖ ≤ 1 → |fderiv ℝ u z v| ≤ B) :
    nativeJetBound V (2 * B) 0 u := by
  refine ⟨sm, bounded_to_half hb u (fun z hz => size z hz) ?_⟩
  intro x hx y hy
  refine cv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (sm z hz).differentiableAt (by simp)) ?_ hy hx
  intro z hz
  exact opNorm_le_of_unit_norm hb fun v hv => der z hz v hv.le

omit [FiniteDimensional ℂ E] in
private theorem plane_bound {V : Set E} (op : IsOpen V) {g A : E → Bilin} {u : E → ℝ}
    {R C : ℝ} (hr : 1 ≤ R) (order : SpatialMetricFirst V g R) (ha : nativeJetBound V C 1 A)
    (line : ∀ z ∈ V, ContDiffAt ℝ ∞ u z ∧ |u z| ≤ C ∧
      ∀ v, g z v v = A z v v + spatialPlaneTrace u z v / 2)
    (z : E) (hz : z ∈ V) (v : E) (hv : ‖v‖ ≤ 1) :
    |spatialPlaneTrace u z v| ≤ 2 * (R + C) ∧
      ∀ w : E, ‖w‖ ≤ 1 → |fderiv ℝ (fun y => spatialPlaneTrace u y v) z w| ≤ 2 * (R + C) := by
  have left := jet_contract op (apply ℝ (E →L[ℝ] ℝ) v)
    (fun L => (L.le_opNorm_of_le hv).trans (mul_one _).le) ha
  have slot : nativeJetBound V C 1 (fun y => A y v v) :=
    jet_contract op (apply ℝ ℝ v) (fun L => (L.le_opNorm_of_le hv).trans (mul_one _).le) left
  have hr₀ := zero_lt_one.trans_le hr
  obtain ⟨lo, hi⟩ := (order z hz).1 v
  have pos : 0 ≤ g z v v :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans lo) hr₀
  have upper : g z v v ≤ R :=
    hi.trans (mul_le_of_le_one_right hr₀.le (pow_le_one₀ (norm_nonneg _) hv))
  constructor
  · have b : |A z v v| ≤ C := slot.1.2.1 z hz
    rw [abs_le] at b ⊢
    constructor <;> linarith only [(line z hz).2.2 v, b, pos, upper, hr]
  intro w hw
  have smooth : DifferentiableAt ℝ (fun y => spatialPlaneTrace u y v) z := by
    have dd := (((line z hz).1.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := 1) (by simp)).differentiableAt_one
    exact ((dd.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const v)).add
      ((dd.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
  have eq : (fun y => g y v v) =ᶠ[𝓝 z] fun y => A y v v + (2 : ℝ)⁻¹ * spatialPlaneTrace u y v := by
    filter_upwards [op.mem_nhds hz] with y hy
    rw [(line y hy).2.2, div_eq_inv_mul]
  have dg := (order z hz).2 v v w hv hv hw
  have da : |fderiv ℝ (fun y => A y v v) z w| ≤ C := (slot.2 w hw).2.1 z hz
  rw [eq.fderiv_eq, fderiv_fun_add ((slot.1.1 z hz).differentiableAt (by simp))
    (smooth.const_mul _), fderiv_const_mul smooth, add_apply, smul_apply, smul_eq_mul] at dg
  rw [abs_le] at dg da ⊢
  constructor <;> linarith only [da, dg]

omit [FiniteDimensional ℂ E] in
/-- Half the radius lost in the two reflection arguments suffices
on every ball inside the smaller set, uniformly in its center. -/
theorem spatial_initial_jet (p : E) (r R C : ℝ) : SpatialInitialJet p r R C := by
  unfold SpatialInitialJet
  intro V hr hR hC
  let W := ball p (3 * r / 2)
  have cv : Convex ℝ W := convex_ball _ _
  have sub : W ⊆ V := ball_subset_ball (by linarith)
  obtain ⟨D, _, est⟩ := spatial_line_hessian E (r / 4) (2 * (R + C)) (by positivity)
    (by linarith)
  let B := max C D
  have hb : 1 ≤ B := hC.trans (le_max_left _ _)
  have hn := zero_le_one.trans hb
  refine ⟨2 * B, by linarith, ?_⟩
  intro g A u order ha line
  have bound (x : E) (hx : x ∈ W) := est u x (by
    have inside : closedBall x (2 * (r / 4)) ⊆ V :=
      closedBall_subset_ball' (by linarith [mem_ball.mp hx])
    intro z hz
    exact ⟨(line z (inside hz)).1, (line z (inside hz)).2.1.trans (by linarith),
      plane_bound isOpen_ball hR order ha line z (inside hz)⟩)
  refine ⟨zero_jet cv hn u (fun z hz => (line z (sub hz)).1)
    (fun z hz => (line z (sub hz)).2.1.trans (le_max_left _ _))
    (fun z hz v hv => ((bound z hz).1 v hv).trans (le_max_right _ _)), ?_⟩
  intro v hv
  refine zero_jet cv hn _ (fun z hz =>
    ((line z (sub hz)).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    (fun z hz => ((bound z hz).1 v hv).trans (le_max_right _ _)) ?_
  intro z hz w hw
  have du := ((line z (sub hz)).1.fderiv_right (m := 1) (by simp)).differentiableAt_one
  rw [fderiv_clm_apply du (differentiableAt_const v)]
  simpa [B] using (((bound z hz).2 w v hw hv).trans (le_max_right C D))


end MMPCheck.Projective
end
