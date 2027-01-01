/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AtlasRatio
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Testing the same ratio on every tuple in an open submanifold -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
universe u
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type u} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

open private moving_real_derivative from MovingGram

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ U] in
private theorem inclusion_derivative (D : TopologicalSpace.Opens U) (x : D) :
    (mfderiv IC IC (Subtype.val : D → U) x : F →L[ℂ] F) = ContinuousLinearMap.id ℂ F := by
  have hj : ContMDiff IC IC ∞ (Subtype.val : D → U) := contMDiff_subtype_val
  have e := moving_real_derivative (Subtype.val : D → U) x (hj.mdifferentiable (by simp) x)
  rw [mfderiv_subtype_val] at e
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun e.symm v

variable [T2Space U]

/-- Extend the coordinate functions off the open arbitrarily. Only
their germs at the given point are used in the volume formula. -/
theorem open_ratio (D : TopologicalSpace.Opens U)
    {r : U → (Sℂ ⟶ X)}
    {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis Iₙ ℂ F} {ℓ : ℕ} {W : X → X.Opens} {d : X → X.functionField}
    {H : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric II U} {R : U → ℝ}
    (hs : nativeDiscPointSections F (fun y => r y pt) (fun y => nativeDiscPointEvaluation (r y)))
    (hr : IsKltRatio r Q E ℓ W d H C h R) :
    IsKltRatio (r ∘ (Subtype.val : D → U)) Q E ℓ W d H C (h.restrictOpen D)
      (R ∘ Subtype.val) := by
  intro x
  let j : D → U := Subtype.val
  have hj : ContMDiff IC IC ∞ j := contMDiff_subtype_val
  have hn : LinearMap.det (mfderiv IC IC j x : F →L[ℂ] F).toLinearMap ≠ 0 := by
    unfold j
    rw [inclusion_derivative D x]
    change LinearMap.det (LinearMap.id : F →ₗ[ℂ] F) ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  refine ⟨(hr (j x)).1, ?_, ?_⟩
  · obtain ⟨c⟩ := (hr (j x)).2.1
    exact ⟨atlasTuple hs j hj x hn c⟩
  intro c i hi
  let ψ := Function.extend j c.ψ 0
  have eq : ψ ∘ j = c.ψ := funext fun y => Subtype.val_injective.extend_apply _ _ _
  have germ : ∀ᶠ y in 𝓝 (j x), ∃ hy : r y pt ∈ c.patch, ∀ l,
      ψ y l = nativeDiscPointEvaluation (r y)
        (X.presheaf.germ c.patch (r y pt) hy (c.sections l)) := by
    rw [← D.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x, Filter.eventually_map]
    filter_upwards [c.germ] with y hy
    rw [show ψ y.val = c.ψ y from congrFun eq y]
    exact hy
  have sm : ContMDiffAt IC 𝓘(ℂ, Iₙ → ℂ) ∞ ψ (j x) := by
    refine contMDiffAt_pi_space.mpr fun l =>
      hs.2 c.patch (j x) c.mem (c.sections l) (fun y => ψ y l) ?_
    filter_upwards [germ] with y hy
    intro _
    exact hy.choose_spec l
  have diff : (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ x : F →L[ℂ] (Iₙ → ℂ)) =
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) ψ (j x) : F →L[ℂ] (Iₙ → ℂ)) := by
    rw [← eq, mfderiv_comp x (sm.mdifferentiableAt (by simp))
      (hj.mdifferentiable (by simp) x)]
    unfold j
    rw [inclusion_derivative D x]
    rfl
  let b : KltChart r E (j x) :=
    ⟨c.patch, c.mem, c.sections, ψ, germ, by rw [← diff]; exact c.nonsingular⟩
  obtain ⟨hu, he⟩ := (hr (j x)).2.2 b i hi
  refine ⟨hu, fun a ha => ?_⟩
  rw [diff]
  exact he a ha

end MMPCheck
end
