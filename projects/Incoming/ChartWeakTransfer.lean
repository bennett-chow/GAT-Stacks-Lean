/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the incoming weak current on two regular atlases.
-/
import InitialForms
import DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-! # The weak initial current under a change of regular atlas

For a parameterization ψ on V, use b ∘ ψ on U. Both tests integrate over
the same model space, with the same Haar measure and test function. The
chain rule identifies both slots of the two-forms on the support of the
test. The term with the initial potential is unchanged by composition.
-/

noncomputable section

open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Manifold ContDiff Topology

namespace MMPCheck

open private regular_test_eq from InitialRegular
open private support_pull_eval from RicciFlow.Geometry.Flow.RicciFlow.NativeSupportPullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V U : Type*} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace E V] [ChartedSpace E U]
    [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ U]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- The family of forms need agree with the pullback only near zero
from the right. No surjectivity of the comparison map is required. -/
theorem weak_initial_transfer (b : V → U) (hb : ContMDiff IC IC ∞ b)
    (hi : Function.Injective b) (hd : ∀ x, Function.Injective (mfderiv II II b x))
    {Aₜ : ℝ → DifferentialForm II U 2} {ν : ℝ → DifferentialForm II V 2}
    {A : DifferentialForm II U 2} {B : DifferentialForm II V 2} {u : U → ℝ}
    (hA : B = pullback b (SchwarzPotential.contMDiff_real_of_complex hb) A)
    (hω : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ν t = pullback b (SchwarzPotential.contMDiff_real_of_complex hb) (Aₜ t))
    (hw : WeakInitialForms Aₜ A u) :
    WeakInitialForms ν B (u ∘ b) := by
  intro D ψ ho hinj hψ v w η hη hk hs
  have hR := SchwarzPotential.contMDiff_real_of_complex hb
  have chain (z : E) (hz : z ∈ D) :
      mfderiv II II (b ∘ ψ) z =
        (mfderiv II II b (ψ z)).comp (mfderiv II II ψ z) :=
    mfderiv_comp z (hR.mdifferentiable (by simp) _)
      (mdifferentiableAt_real_of_complex ((hψ z hz).1.mdifferentiableAt (by simp)))
  have hi' : InjOn (b ∘ ψ) D := fun _ hx _ hy he => hinj hx hy (hi he)
  have hψ' (z : E) (hz : z ∈ D) :
      ContMDiffAt IC IC ∞ (b ∘ ψ) z ∧ Function.Injective (mfderiv II II (b ∘ ψ) z) := by
    refine ⟨(hb _).comp z (hψ z hz).1, ?_⟩
    rw [chain z hz]
    exact fun _ _ he => (hψ z hz).2 (hd _ he)
  have eq (C : DifferentialForm II U 2) :
      (∫ z, currentComponent (pullback b hR C) ψ v w z * η z ∂modelHaar) =
        ∫ z, currentComponent C (b ∘ ψ) v w z * η z ∂modelHaar := by
    apply regular_test_eq hs
    intro z hz
    unfold currentComponent
    rw [support_pull_eval, chain z hz]
    rfl
  have hlim := hw D (b ∘ ψ) ho hi' hψ' v w η hη hk hs
  rw [hA, eq A]
  refine hlim.congr' ?_
  filter_upwards [hω] with t ht
  rw [ht]
  exact (eq (Aₜ t)).symm

/-- Use the real diffeomorphism identifying the two presentations and
the holomorphicity of its forward map. Only proper times enter. -/
theorem atlas_weak_initial (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {T : ℝ} (hT : 0 < T)
    {Aₜ : ℝ → DifferentialForm II U 2} {ν : ℝ → DifferentialForm II V 2}
    {A : DifferentialForm II U 2} {B : DifferentialForm II V 2} {u : U → ℝ}
    (hA : B = pullback b b.contMDiff A)
    (hω : ∀ t ∈ Ioo 0 T, ν t = pullback b b.contMDiff (Aₜ t))
    (hw : WeakInitialForms Aₜ A u) :
    WeakInitialForms ν B (u ∘ b) := by
  refine weak_initial_transfer b hb b.injective
    (fun x => (b.mfderivToContinuousLinearEquiv (by simp) x).injective) hA ?_ hw
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  exact hω t ht

/-- On the pullback of the prescribed metric family, Hermitian symmetry
at proper times gives the required identity of the varying forms. -/
theorem atlas_metric_weak_initial [T2Space V]
    (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {T : ℝ} (hT : 0 < T) {g : ℝ → SmoothRiemannianMetric II U}
    {A : DifferentialForm II U 2} {B : DifferentialForm II V 2} {u : U → ℝ}
    (hA : B = pullback b b.contMDiff A)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t))
    (hw : WeakInitialForms (fun t => canonicalFundamentalForm (g t)) A u) :
    WeakInitialForms (fun t => canonicalFundamentalForm
      (Diffeomorph.pullbackMetricCross (g t) b)) B (u ∘ b) := by
  refine atlas_weak_initial b hb hT hA ?_ hw
  intro t ht
  let G := Diffeomorph.pullbackMetricCross (g t) b
  have hJ := fun x => canonicalRealTangentJ_mfderiv (hb.mdifferentiable (by simp) x)
  have hG : CanonicalKahler.Hermitian G := by
    intro x v w
    unfold G
    rw [Diffeomorph.pullbackMetricCross_inner, Diffeomorph.pullbackMetricCross_inner,
      hJ, hJ, hg t ht]
  refine (canonicalFundamentalForm_unique G hG _ ?_).symm
  intro x v w
  unfold G
  rw [support_pull_eval, canonicalFundamentalForm_apply (g t) (hg t ht),
    Diffeomorph.pullbackMetricCross_inner, hJ]

end MMPCheck
end
