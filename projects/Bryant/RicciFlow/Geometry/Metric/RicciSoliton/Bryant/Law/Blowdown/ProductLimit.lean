/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalLimitEquation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.SpacetimeAscoli

/-! # The limiting Lichnerowicz solution on the full round product -/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

set_option backward.isDefEq.respectTransparency false in
/-- The raw subsequential bilinear limit determines a spatially smooth,
jointly continuous, symmetric, translation-invariant actual solution on
the shrinking cylinder, on every closed interior time interval. -/
theorem normalLimit_solves_product [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : gradientRicciSoliton g (-f) 0) {R m : ℕ → ℝ} {A : ℕ → Two} (hr : Tendsto R atTop atTop)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i))
    (hsym : ∀ i x v w, A i x (vec2 (I := I₄) v w) = A i x (vec2 (I := I₄) w v))
    {U : ℝ → Cart → CartesianBilinear}
    (hsU : ∀ t, ContDiffOn ℝ ∞ (U t) {x | (t,x) ∈ polarSpacetime})
    (hg : PolarJointJets (fun n => polarGramModel C (R n)) polarCylinderMetricForm)
    (hj : PolarJointJets (fun n t => normalMovingForm C (R n) (m n) t (A n)) U)
    (hv : ∀ p ∈ polarSpacetime, Tendsto (fun q : ℕ × (ℝ × Cart) => normalMovingForm C
      (R q.1) (m q.1) q.2.1 (A q.1) q.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (U p.1 p.2)))
    {s T : ℝ} (hs₀ : 0 < s) (hT : T < 1) :
    let F t := fromPuncturedTensor (puncturedTensorAt U t)
    SolvesShrinkingCylinderLichnerowicz F s T ∧
      tensor0SFamilyContinuousOnSet (I := P) 2 (Icc s T) (fun t x => F t x) ∧
      ∀ t ∈ Icc s T, AxiallyInvariant (F t) := by
  let K := Icc s T
  have hK (t : ℝ) (ht : t ∈ K) : t ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.trans_le ht.1, ht.2.trans_lt hT⟩
  have hE {t : ℝ} (ht : t ∈ Ioo 0 1) := normalLimit_equation_axis C hs hr hA hsU hg hj hv ht
  dsimp only
  refine ⟨fromPuncturedTensor_solves (puncturedTensorAt U) ?_ ?_,
    fromPuncturedTensor_continuous (puncturedTensorAt_continuous U
      (fun t ht => polar_slice_smooth hsU (hK t ht)) ?_),?_⟩
  · intro t ht y u v
    rw [puncturedTensorAt_eq U (polar_slice_smooth hsU (hK t ht))]
    change U t y u v = U t y v u
    have h : Tendsto (fun i => normalMovingForm C (R i) (m i) t (A i) y) atTop (𝓝 (U t y)) :=
      (hv (t,(y : Cart)) ⟨hK t ht,y.property⟩).comp (tendsto_id.prodMk tendsto_const_nhds)
    let ev (u v : Cart) := (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ u)
    apply tendsto_nhds_unique_of_eventuallyEq ((ev u v).continuous.continuousAt.tendsto.comp h)
      ((ev v u).continuous.continuousAt.tendsto.comp h)
    apply Filter.Eventually.of_forall
    intro i
    change normalMovingForm C (R i) (m i) t (A i) y u v =
      normalMovingForm C (R i) (m i) t (A i) y v u
    rw [normalMovingForm_apply,normalMovingForm_apply]
    unfold normalMovingTensor
    exact congrArg (fun z : ℝ => m i * z) (hsym i _ _ _)
  · intro t ht ht' y u v
    have hti := hK t ⟨ht.1.le,ht.2⟩
    apply ((hE hti y u v).1.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds hti] with r hri
    rw [puncturedTensorAt_eq U (polar_slice_smooth hsU hri)]
    rfl
  · have hc := continuousOn_of_joint_limit (D := polarSpacetime)
      (fun i p => normalMovingForm C (R i) (m i) p.1 (A i) p.2) (fun p => U p.1 p.2) hv
    let F (p : K × puncturedBlowdown) : ℝ × Cart := (p.1,p.2)
    have hF : Continuous F := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    exact hc.comp_continuous hF (fun p => ⟨hK _ p.1.property,p.2.property⟩)
  · intro t ht
    have hti := hK t ht
    apply fromPuncturedTensor_axiallyInvariant hti.2
    intro y q
    have hh := (hE hti y (q 0) (q 1)).2
    have hq : vec2 (I := I₄) (x := y) (q 0) (q 1) = q := by funext i; fin_cases i <;> rfl
    rwa [hq] at hh

end BryantLaw
