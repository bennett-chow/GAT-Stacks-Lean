/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Profile
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Cartesian

/-! One global smooth defining observable for all controlled boundary slices in a marked shell. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient E 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

structure IsBoundaryRadius (Q : RoundSphereQuotient E 3) (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : M) (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (u : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ u
  inside : ∀ x, (riemannianEDistOf g x p).toReal ≤ 9 / 8 → u x = 5 / 4
  outside : ∀ x, 15 / 8 ≤ (riemannianEDistOf g x p).toReal → u x = 7 / 4
  model : ∀ z ∈ roundShell Q (1 / 2) 2, u (e z) = collarRadiusProfile z.1.val
  original : ∀ x, (riemannianEDistOf g x p).toReal ∈ Icc (9 / 8 : ℝ) (15 / 8) →
    x ∈ e.target ∧ e.symm x ∈ roundShell Q (1 / 2) 2 ∧ u x = collarRadiusProfile (e.symm x).1.val

/-- The clipped radial coordinate is globally smooth even at the cut locus of the original
distance. The patching regions are constant before any switch between the chart and the core. -/
theorem IsMarkedRoundShellApproximation.exists_boundary_radius
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] {ε : ℝ}
    (H : IsMarkedRoundShellApproximation Q g p (1 / 2) 2 ε e) (hε : ε ≤ 1 / 64) :
    ∃ u : M → ℝ, IsBoundaryRadius Q g p e u := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let d (x : M) := dist x p
  let t (x : M) := (e.symm x).1.val
  let f (x : M) := collarRadiusProfile (t x)
  let u (x : M) := if d x < 9/8 then 5/4 else if 15/8 < d x then 7/4 else f x
  have hd : Continuous d := continuous_id.dist continuous_const
  have cap (x : M) (h₁ : 1/2 ≤ d x) (h₂ : d x ≤ 2) : x ∈ e.target ∧ |t x-d x| < ε :=
    H.capture x h₁ h₂
  have low (x : M) (hx : d x < 19/16) : u x = 5/4 := by
    by_cases h : d x < 9/8
    · simp [u,h]
    have ht := (abs_lt.mp (cap x (by linarith) (by linarith)).2).2
    simp only [u,ite_eq_right h,ite_eq_right (show ¬ 15/8 < d x by linarith),f]
    exact collarRadiusProfile_low (by linarith)
  have high (x : M) (hx : 29/16 < d x) : u x = 7/4 := by
    have h : ¬ d x < 9/8 := by linarith
    by_cases h' : 15/8 < d x
    · simp [u,h,h']
    have ht := (abs_lt.mp (cap x (by linarith) (by linarith)).2).1
    simp only [u,ite_eq_right h,ite_eq_right h',f]
    exact collarRadiusProfile_high (by linarith)
  have mid (x : M) (h₁ : 9/8 ≤ d x) (h₂ : d x ≤ 15/8) : u x = f x := by
    simp [u,not_lt.mpr h₁,not_lt.mpr h₂]
  refine ⟨u,?_,fun x hx => low x (by change d x ≤ _ at hx; linarith),
    fun x hx => high x (by change _ ≤ d x at hx; linarith),?_,?_⟩
  · intro x
    by_cases h₁ : d x < 19/16
    · apply (contMDiffAt_const (c := (5/4:ℝ))).congr_of_eventuallyEq
      filter_upwards [(hd.continuousAt.eventually_lt_const h₁)] with y hy
      exact low y hy
    by_cases h₂ : 29/16 < d x
    · apply (contMDiffAt_const (c := (7/4:ℝ))).congr_of_eventuallyEq
      filter_upwards [(hd.continuousAt.eventually_const_lt h₂)] with y hy
      exact high y hy
    have ht := (cap x (by linarith) (by linarith)).1
    have he := e.symm.contMDiffOn_toFun.contMDiffAt (e.open_target.mem_nhds ht)
    have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ f x :=
      contDiff_collarRadiusProfile.contMDiff.contMDiffAt.comp x
        (contMDiff_subtype_val.contMDiffAt.comp x (contMDiff_fst.contMDiffAt.comp x he))
    apply hf.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually_const_lt (show 9/8 < d x by linarith),
      hd.continuousAt.eventually_lt_const (show d x < 15/8 by linarith)] with y hy hz
    exact mid y hy.le hz.le
  · intro z hz
    have hmark := abs_lt.mp (H.forward z hz)
    change -(ε) < d (e z) - z.1.val ∧ d (e z) - z.1.val < ε at hmark
    by_cases h₁ : d (e z) < 9/8
    · rw [low _ (by linarith),collarRadiusProfile_low (by linarith)]
    by_cases h₂ : 15/8 < d (e z)
    · rw [high _ (by linarith),collarRadiusProfile_high (by linarith)]
    rw [mid _ (le_of_not_gt h₁) (le_of_not_gt h₂)]
    exact congrArg (fun z : positiveRadius × Q.Q => collarRadiusProfile z.1.val)
      (e.left_inv (H.source hz))
  · intro x hx
    change d x ∈ Icc (9/8:ℝ) (15/8) at hx
    obtain ⟨ht,hd'⟩ := cap x (by linarith [hx.1]) (by linarith [hx.2])
    have h := abs_lt.mp hd'
    refine ⟨ht,⟨?_,?_⟩,mid x hx.1 hx.2⟩
    · change _ ≤ t x; linarith [hx.1]
    · change t x ≤ _; linarith [hx.2]

end DifferentialGeometry.FourManifold
