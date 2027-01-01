import IndexTheory.Geometry.AngularRadialRescaling4
import IndexTheory.Geometry.AngularRescaledAnnulusCorrection4
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The actual exterior sphere angular integral at infinity -/
noncomputable section
open Manifold Module Set Filter Metric DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ)




variable (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Ext" => (TopologicalSpace.Opens.mk
  (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- C² coefficient decay on the actual exterior implies that the angular
integral on its actual radius spheres tends to one. The radius ranges only
over genuine exterior spheres, and the decay threshold is independent of the
inner boundary radius. -/
theorem tendsto_integral_normalizedRadial_exteriorSphere_one
    (g : SmoothRiemannianMetric (𝓡 4) Ext)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) {C τ Rdecay : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen Ext g y -
        (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    let q := fun r : Ioi R₀ => exteriorSphereMap R₀ hR₀ r.val r.property
    let o := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen Ext
    let hne : ∀ (r : Ioi R₀) (z : S3), (q r z : E4) ≠ 0 := by
      intro r z
      change r.val • (z : E4) ≠ 0
      exact smul_ne_zero (hR₀.trans_lt r.property).ne' (ne_zero_of_mem_unit_sphere z)
    let u := fun r : Ioi R₀ => normalizeAlong g (q r) (fun z => (q r z : E4))
      (contMDiff_radialFieldAlong_onOpen Ext (q r)) (hne r)
    Tendsto (fun r => integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (u r) (u r).contMDiff (four g o))) atTop (𝓝 1) := by
  intro q o hne u
  let A : TopologicalSpace.Opens E4 :=
    ⟨{x | (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2},
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)⟩
  have hS : sphere (0 : E4) 1 ⊆ (A : Set E4) := by
    intro x hx
    change (1/2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2
    rw [mem_sphere_zero_iff_norm.mp hx]
    norm_num
  let qA := sphereInclusionToOpen (n := 3) A hS
  let oA := (ManifoldOrientation.modelSpace
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A
  have hneA : ∀ z : S3, (qA z : E4) ≠ 0 := fun z => ne_zero_of_mem_unit_sphere z
  let gR := rescaleMetricOnFixedOpen Ext A g
  let uA := fun R => normalizeAlong (gR R) qA (fun z => (qA z : E4))
    (contMDiff_radialFieldAlong_onOpen A qA) hneA
  let f := fun R => integralTopForm σ (sphereOrientation 3 (by decide))
    (DifferentialForm.pullback (uA R) (uA R).contMDiff (four (gR R) oA))
  have hU : ∀ x : E4, R₀+1 ≤ ‖x‖ → x ∈ Ext := by
    intro x hx
    change R₀ < ‖x‖
    linarith
  have hd : ∀ k : ℕ, k ≤ 2 → ∀ y : E4, max Rdecay (R₀+1) ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen Ext g z -
        (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) y‖ ≤ C * ‖y‖ ^ (-τ - (k : ℝ)) := by
    intro k hk y hy
    exact hdecay k hk ⟨y,hU y ((le_max_right _ _).trans hy)⟩
      ((le_max_left _ _).trans hy)
  have hlim : Tendsto f atTop (𝓝 1) :=
    tendsto_integral_normalizedRadial_standardAnnulus_one Ext g σ hC hτ hU hd
  have hlim' : Tendsto (fun r : Ioi R₀ => f r.val) atTop (𝓝 1) :=
    tendsto_comp_val_Ioi_atTop.mpr hlim
  have hlarge : ∀ᶠ r : Ioi R₀ in atTop, 2*R₀ < r.val :=
    (tendsto_Ioi_atTop.mp tendsto_id) (eventually_gt_atTop (2*R₀))
  apply hlim'.congr'
  filter_upwards [hlarge] with r hr
  exact (integral_exteriorSphere_eq_rescaled_annulus R₀ hR₀ g r.val hr σ).symm

end IndexTheory.AngularForm
