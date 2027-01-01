/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import OpenRatio
import RatioRestriction

/-! # Pull the ratio back through a holomorphic identification

First transport arbitrary regular section germs. The inverse identification
then compares all charts and all incident patches, including ones which
were absent from the construction on the larger locus.
-/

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

omit [IsIntegral X] [Algebra ℂ X.functionField]
  [IsManifold IC ∞ U] [IsManifold IC ∞ V] [FiniteDimensional ℂ F] in
/-- Every regular section remains holomorphic under composition. -/
theorem sections_comp {r : U → (Sℂ ⟶ X)}
    (hs : nativeDiscPointSections F (fun y => r y pt) (fun y => nativeDiscPointEvaluation (r y)))
    {j : V → U} (hj : ContMDiff IC IC ∞ j) :
    nativeDiscPointSections F (fun y => r (j y) pt)
      (fun y => nativeDiscPointEvaluation (r (j y))) := by
  have co := hs.1.1.comp hj.continuous
  refine ⟨⟨co, ?_⟩, ?_⟩
  · intro W v hv
    obtain ⟨A, ha, ev⟩ := hs.1.2 W (j v) hv
    exact ⟨A ∘ j, fun a => (ha a).comp hj.continuous.continuousAt,
      fun y hy => ev (j y) hy⟩
  intro W v hv a f hf
  obtain ⟨A, _, ev⟩ := hs.1.2 W (j v) hv
  have ha := hs.2 W (j v) hv a (fun y => A y a) (Eventually.of_forall fun y hy => ev y hy a)
  refine (ha.comp v (hj v)).congr_of_eventuallyEq ?_
  filter_upwards [hf, co.continuousAt.eventually (W.isOpen.eventually_mem hv)] with y hy hW
  exact (hy hW).trans (ev _ hW a).symm

variable [T2Space U] [T2Space V]

/-- The ratio evaluated in the pullback metric is the original scalar. -/
theorem pulled_ratio (b : V ≃ₘ⟮II, II⟯ U)
    (hb : ContMDiff IC IC ∞ b) (hi : ContMDiff IC IC ∞ b.symm)
    {r : U → (Sℂ ⟶ X)}
    {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis Iₙ ℂ F} {ℓ : ℕ} {W : X → X.Opens} {d : X → X.functionField}
    {H : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric II U} {R : U → ℝ}
    (hs : nativeDiscPointSections F (fun y => r y pt) (fun y => nativeDiscPointEvaluation (r y)))
    (hℓ : 0 < ℓ) (hp : ∀ i x, r x pt ∈ W i → 0 < H i (r x))
    (hr : IsKltRatio r Q E ℓ W d H C h R) :
    IsKltRatio (r ∘ b) Q E ℓ W d H C (Diffeomorph.pullbackMetricCross h b) (R ∘ b) := by
  have he : (r ∘ b) ∘ b.symm = r := funext fun y => congrArg r (b.apply_symm_apply y)
  have hc (v : V) : Nonempty (KltChart (r ∘ b) E v) := by
    obtain ⟨c⟩ := (hr (b v)).2.1
    exact ⟨atlasTuple hs b hb v (atlas_det_ne_zero b hb v) c⟩
  apply atlas_ratio b.symm hi (r := r ∘ b) (R := R) (sections_comp hs hb) hc hℓ
    (fun i v => hp i (b v))
  rw [he, Diffeomorph.pullbackMetricCross_trans, b.symm_trans_self,
    Diffeomorph.pullbackMetricCross_refl]
  exact hr

end MMPCheck
end
