/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNullDescent

/-! # Vertical vanishing from the two original endpoint potentials -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Extend the diagonal identity from a set accumulating at
the chart point. The target map is only a holomorphic germ
through the source map, with no invertibility assumption. -/
def nativeDiscVerticalLeviContract (Θ : Form E M 2) : Prop :=
  ∀ {F G K : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup K] [NormedSpace ℂ K]
    (c : OpenPartialHomeomorph M E) (x : E) (ψ : E → F) (Λ : F → G) (ρ : E → G)
    (e : F ≃L[ℂ] K) (P : F → ℝ) (Q : G → ℝ),
    c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M → x ∈ c.target →
    ContDiffAt ℂ ∞ ψ x → ContDiffAt ℂ 2 Λ (ψ x) → Λ ∘ ψ =ᶠ[𝓝 x] ρ →
    ContDiffAt ℝ 2 P (ψ x) → ContDiffAt ℝ 2 Q (ρ x) →
    (∃ᶠ y in 𝓝 x, ∀ w : E,
      let D := mfderiv II II c.symm y
      nativeDiscLevi (P ∘ ψ) y w + nativeDiscLevi (Q ∘ ρ) y w =
        Θ (c.symm y) ![D w, J (c.symm y) (D w)]) →
    let φ := fun q => e (ψ (c q))
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, K) ∞ φ (c.symm x) ∧
      ∀ u, mfderiv II 𝓘(ℝ, K) φ (c.symm x) u = 0 →
        Θ (c.symm x) ![u, J (c.symm x) u] = 0

open DifferentialGeometry.DifferentialForm
open private canonicalJ_in_preferred_coordinates
  from RicciFlow.Analysis.Complex.CanonicalRealTangentJMap
open private twoFormCurry twoFormCurry_apply from RicciFlow.Analysis.Complex.PositiveReal11Metric

omit [FiniteDimensional ℂ E] in
private lemma endpoint_continuous {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (w : E) :
    ContinuousAt (fun y => nativeDiscLevi f y w) x := by
  have hc := ((hf.fderiv_right (m := 1) (by decide)).fderiv_right
    (m := 0) (by decide)).continuousAt
  have hw : ContinuousAt (fun _ : E => w) x := continuousAt_const
  have hi := hw.const_smul Complex.I
  exact (((hc.clm_apply hw).clm_apply hw).add ((hc.clm_apply hi).clm_apply hi)).div_const 2

omit [FiniteDimensional ℂ E] in
private lemma twisted_continuous (Θ : Form E M 2) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (x : E) (hx : x ∈ c.target) (w : E) :
    ContinuousAt (fun y =>
      let D := mfderiv II II c.symm y
      Θ (c.symm y) ![D w, J (c.symm y) (D w)]) x := by
  let α : ∀ y : M, TangentSpace II y [⋀^Fin 2]→L[ℝ] ℝ := fun y => Θ y
  let a : E → E [⋀^Fin 2]→L[ℝ] ℝ := fun y =>
    (Θ (c.symm y)).compContinuousLinearMap (mfderiv II II c.symm y)
  have hs := contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hx
  have hα : ContMDiffAt II ((II).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace II) ℝ
          (Bundle.Trivial M ℝ)))) (c.symm x) := Θ.contMDiff (c.symm x)
  have hh := hs.alternating_pullback hα
  rw [contMDiffAt_section] at hh
  have ha : ContDiffAt ℝ ∞ a x := by
    refine contMDiffAt_iff_contDiffAt.mp
      (hh.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    exact (trivializationAt_continuousAlternatingMap_modelSpace 2 x y _).symm
  have ht := (twoFormCurry (E := E)).continuous.continuousAt.comp ha.continuousAt
  have hw : ContinuousAt (fun _ : E => w) x := continuousAt_const
  refine ((ht.clm_apply hw).clm_apply (hw.const_smul Complex.I)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.eventually_mem hx] with y hy
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
  have hj := canonicalRealTangentJ_mfderiv hd w
  erw [canonicalJ_in_preferred_coordinates (E := E) y w] at hj
  let D := mfderiv II II c.symm y
  have he : D ∘ ![w, Complex.I • w] = ![D w, J (c.symm y) (D w)] := by
    funext i
    fin_cases i
    · rfl
    exact hj
  change Θ (c.symm y) ![D w, J (c.symm y) (D w)] = twoFormCurry (a y) w (Complex.I • w)
  rw [twoFormCurry_apply, ← he]
  rfl

omit [FiniteDimensional ℂ E] in
/-- Use the actual inverse chart on tangent vectors and the
holomorphic germ into the target. Only the chart derivative is
inverted, including at exceptional points. -/
theorem native_disc_vertical_levi (Θ : Form E M 2) : nativeDiscVerticalLeviContract Θ := by
  intro F G K _ _ _ _ _ _ c x ψ Λ ρ e P Q hc hx hψ hΛ he hp hq hfreq φ
  have hs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, K) ∞ φ (c.symm x) := by
    have ht : ContDiffAt ℂ ∞ (⇑e ∘ ψ) (c (c.symm x)) := by
      rw [c.right_inv hx]
      exact e.contDiff.contDiffAt.comp x hψ
    exact ht.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas hc (c.map_target hx))
  refine ⟨hs, ?_⟩
  have hp' : ContDiffAt ℂ 2 ψ x := hψ.of_le (by simp)
  have hρ : ContDiffAt ℂ 2 ρ x := (hΛ.comp x hp').congr_of_eventuallyEq he.symm
  obtain ⟨hP, h₀⟩ := native_disc_pullback ψ P x hp' hp
  obtain ⟨hQ, h₁⟩ := native_disc_pullback ρ Q x hρ hq
  have hid (w : E) :
      let D := mfderiv II II c.symm x
      nativeDiscLevi (P ∘ ψ) x w + nativeDiscLevi (Q ∘ ρ) x w =
        Θ (c.symm x) ![D w, J (c.symm x) (D w)] := by
    have ht := ((endpoint_continuous hP w).add (endpoint_continuous hQ w)).sub
      (twisted_continuous Θ c hc x hx w)
    by_contra h
    exact hfreq ((ht.eventually_ne (sub_ne_zero.mpr h)).mono fun y hy hy' =>
      hy (sub_eq_zero.mpr (hy' w)))
  have hr := ComplexManifold.maximalAtlas_real hc
  have hd : c.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  intro u hu
  have hsur : ∃ w : E, mfderiv II II c.symm x w = u := (hd.symm.mfderiv_bijective hx).2 u
  obtain ⟨w, rfl⟩ := hsur
  have hf : φ ∘ c.symm =ᶠ[𝓝 x] ⇑e ∘ ψ := by
    filter_upwards [c.open_target.eventually_mem hx] with y hy
    simp only [φ, Function.comp_apply, c.right_inv hy]
  have hcomp := mfderiv_comp x
    (ComplexManifold.mdifferentiableAt_real_of_complex (hs.mdifferentiableAt (by simp)))
    (hd.mdifferentiableAt_symm hx)
  have hdiff := hp'.differentiableAt (by decide)
  have he' : DifferentiableAt ℂ (⇑e ∘ ψ) x := e.differentiableAt.comp x hdiff
  rw [hf.mfderiv_eq, mfderiv_eq_fderiv, he'.fderiv_restrictScalars ℝ,
    fderiv_comp x e.differentiableAt hdiff, e.fderiv] at hcomp
  have hz : fderiv ℂ ψ x w = 0 := by
    apply e.injective
    rw [_root_.map_zero]
    exact (DFunLike.congr_fun hcomp w).trans hu
  have hz' : fderiv ℂ ρ x w = 0 := by
    rw [← he.fderiv_eq, fderiv_comp x (hΛ.differentiableAt (by decide)) hdiff,
      ContinuousLinearMap.comp_apply, hz, _root_.map_zero]
  change Θ (c.symm x) ![mfderiv II II c.symm x w, J (c.symm x) (mfderiv II II c.symm x w)] = 0
  exact (hid w).symm.trans (by rw [h₀, h₁, hz, hz']; simp [nativeDiscLevi])

end DifferentialGeometry.PDE.RicciFlow
end
