/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RemovableCenter

/-! # Smooth extension of a bounded drift solution over a deleted chart center -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open scoped ContDiff Topology Manifold
open BryantBlueprint
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)
private local instance : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V _
local notation "Vec" => Cₛ^∞⟮model; V, (TangentSpace model : c.Domain → Type _)⟯
local notation "Test" => dirichletTestFields (univ : Set c.Domain)

/-- A bounded smooth tangent field on a punctured chart that is drift harmonic
near the missing point has a smooth extension. The equation holds through
the missing point with its supplied smooth forcing. -/
theorem removable_punctured_drift (g : SmoothRiemannianMetric model c.Domain)
    (f : C^∞⟮model, c.Domain; ℝ⟯) (hs : PositiveSolitonChart g f)
    (U : (z : c.Domain) → TangentSpace model z) (F : Vec)
    (hF : ∀ᶠ z in 𝓝 c.origin, F z = 0) {K : ℝ}
    (hU : ∀ᶠ z in 𝓝 c.origin, √(g.inner z (U z) (U z)) ≤ K)
    (hloc : ∀ z ≠ c.origin, ∃ Y : Vec, (∀ᶠ w in 𝓝 z, U w = Y w) ∧
      weightedVectorLaplacian g (-f) Y z = F z) :
    ∃ Z : Vec, (∀ z, weightedVectorLaplacian g (-f) Z z = F z) ∧
      ∀ z ≠ c.origin, Z z = U z := by
  classical
  obtain ⟨β, hβU⟩ := (SmoothBumpFunction.nhds_basis_support (I := model) (c := c.origin) hU).ex_mem
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans hU.self_of_nhds
  let A := fun z => β z • U z
  let Y := fun z (hz : z ≠ c.origin) => (hloc z hz).choose
  let P := fun z (hz : z ≠ c.origin) => smoothSmul β β.contMDiff (Y z hz)
  have hY (z) (hz : z ≠ c.origin) := (hloc z hz).choose_spec
  have hP (z) (hz : z ≠ c.origin) : ∀ᶠ w in 𝓝 z, A w = P z hz w :=
    (hY z hz).1.mono fun w hw => congrArg (β w • ·) hw
  let q : (z : c.Domain) → TangentSpace model z := fun z =>
    if hz : z = c.origin then 0 else weightedVectorLaplacian g (-f) (P z hz) z
  have hqeq (z) (hz : z ≠ c.origin) (Z : Vec) (hZ : ∀ᶠ w in 𝓝 z, A w = Z w) :
      q z = weightedVectorLaplacian g (-f) Z z := by
    rw [show q z = _ from dite_eq_right hz]
    exact weightedVectorLaplacian_congr_locally (-f) _ _
      ((hP z hz).and hZ |>.mono fun _ h => h.1.symm.trans h.2)
  have hq0 : ∀ᶠ z in 𝓝 c.origin, q z = (0 : TangentSpace model z) := by
    filter_upwards [β.eventuallyEq_one.eventually_nhds, hF] with z hβ hFz
    by_cases hz : z = c.origin
    · exact dite_eq_left hz
    · rw [hqeq z hz (Y z hz) (by
        filter_upwards [hβ, (hY z hz).1] with w hw hy
        change β w • U w = Y z hz w
        rw [show β w = 1 from hw, one_smul, hy])]
      exact (hY z hz).2.trans hFz
  have hqc : ContMDiff model (model.prod 𝓘(ℝ, V)) ∞ (fun z => TotalSpace.mk' V z (q z)) := by
    intro z
    by_cases hz : z = c.origin
    · subst z
      exact (0 : Vec).contMDiff.contMDiffAt.congr_of_eventuallyEq
        (hq0.mono fun w hw => congrArg (TotalSpace.mk w) hw)
    · apply (weightedVectorLaplacianSection g (-f) (P z hz)).contMDiff.contMDiffAt
        |>.congr_of_eventuallyEq
      filter_upwards [(hP z hz).eventually_nhds, isOpen_ne.mem_nhds hz] with w hw hn
      apply congrArg (TotalSpace.mk w)
      exact (hqeq w hn (P z hz) hw).trans (weightedVectorLaplacianSection_apply ..).symm
  have hqK (z : c.Domain) (hz : z ∉ tsupport β) : q z = 0 := by
    by_cases ho : z = c.origin
    · exact dite_eq_left ho
    · have he : ∀ᶠ w in 𝓝 z, A w = (0 : Vec) w := by
        filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz] with w hw
        change β w • U w = 0
        rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
      rw [hqeq z ho 0 he, ← weightedVectorLaplacianSection_apply]
      exact weightedVectorLaplacianSection_zero _ _ _ (.of_forall fun _ => rfl)
  let Q : Test := ⟨⟨q, hqc⟩, tsupport β, β.hasCompactSupport, subset_univ _, hqK⟩
  have hA (z) : √(g.inner z (A z) (A z)) ≤ K := by
    change √(g.inner z (β z • U z) (β z • U z)) ≤ K
    rw [Riemannian.sqrt_inner_smul, abs_of_nonneg β.nonneg]
    by_cases hz : z ∈ tsupport β
    · exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) β.le_one).trans (hβU hz)
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact hK
  obtain ⟨Z, hZ, he⟩ := c.removable_compact_solution g f hs A Q hq0 hA β.hasCompactSupport
    (fun z hz => by change β z • U z = 0; rw [image_eq_zero_of_notMem_tsupport hz, zero_smul])
    (fun z hz => ⟨P z hz, hP z hz, (hqeq z hz _ (hP z hz)).symm⟩)
  let S : (z : c.Domain) → TangentSpace model z := fun z => if z = c.origin then Z z else U z
  have hSZ : ∀ᶠ z in 𝓝 c.origin, S z = Z z := by
    filter_upwards [β.eventuallyEq_one] with z hβ
    by_cases hz : z = c.origin
    · exact ite_eq_left hz
    · rw [show S z = U z from ite_eq_right hz, he z hz]
      change U z = β z • U z
      rw [show β z = 1 from hβ, one_smul]
  have hSY (z) (hz : z ≠ c.origin) : ∀ᶠ w in 𝓝 z, S w = Y z hz w := by
    filter_upwards [(hY z hz).1, isOpen_ne.mem_nhds hz] with w hw hn
    exact (ite_eq_right hn).trans hw
  have hc : ContMDiff model (model.prod 𝓘(ℝ, V)) ∞ (fun z => TotalSpace.mk' V z (S z)) := by
    intro z
    by_cases hz : z = c.origin
    · subst z
      exact Z.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (hSZ.mono fun w hw => congrArg (TotalSpace.mk w) hw)
    · exact (Y z hz).contMDiff.contMDiffAt.congr_of_eventuallyEq
        ((hSY z hz).mono fun w hw => congrArg (TotalSpace.mk w) hw)
  let T : Vec := ⟨S, hc⟩
  refine ⟨T, fun z => ?_, fun z hz => ite_eq_right hz⟩
  by_cases hz : z = c.origin
  · subst z
    exact (weightedVectorLaplacian_congr_locally (-f) T Z hSZ).trans
      ((hZ _).trans (hq0.self_of_nhds.trans hF.self_of_nhds.symm))
  · exact (weightedVectorLaplacian_congr_locally (-f) T _ (hSY z hz)).trans (hY z hz).2

end BryantOrbifold.Chart
