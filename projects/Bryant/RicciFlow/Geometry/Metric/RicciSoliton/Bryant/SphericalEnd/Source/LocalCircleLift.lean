/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CaloricCirclePhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Smooth local phases agreeing with a prescribed real lift

Rotate a smooth circle-valued pair by the negative of its central phase, use
the right half-circle as one angular chart, and rotate back. A continuous
real lift on the central slice then agrees exactly with this phase locally.
-/
noncomputable section
open Set Filter Manifold Function
open scoped Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd

private theorem right_circle_angle {x y : ℝ} (hx : 0 < x) (h : x ^ 2 + y ^ 2 = 1) :
    Real.cos (Real.arctan (y/x)) = x ∧ Real.sin (Real.arctan (y/x)) = y := by
  have he : 1+(y/x)^2 = (1/x)^2 := by
    field_simp
    nlinarith
  rw [Real.cos_arctan,Real.sin_arctan,he,Real.sqrt_sq (by positivity : 0 ≤ 1/x)]
  constructor <;> field_simp

private theorem rotated_circle_angle {c s θ : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (hp : 0 < c * Real.cos θ + s * Real.sin θ) :
    let u := θ + Real.arctan ((s*Real.cos θ-c*Real.sin θ)/(c*Real.cos θ+s*Real.sin θ))
    Real.cos u = c ∧ Real.sin u = s := by
  let a := c*Real.cos θ+s*Real.sin θ
  let b := s*Real.cos θ-c*Real.sin θ
  have h₁ : a^2+b^2=1 := by
    dsimp only [a,b]
    linear_combination (c^2+s^2)*(Real.sin_sq_add_cos_sq θ) + h
  obtain ⟨hc,hs⟩ := right_circle_angle hp h₁
  change Real.cos (θ+Real.arctan (b/a))=c ∧ Real.sin (θ+Real.arctan (b/a))=s
  dsimp only [a,b] at hc hs ⊢
  rw [Real.cos_add,Real.sin_add,hc,hs]
  constructor
  · linear_combination c * Real.sin_sq_add_cos_sq θ
  · linear_combination s * Real.sin_sq_add_cos_sq θ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth circle-valued spacetime pair lifts smoothly on a product neighborhood,
with exact agreement with any chosen continuous lift on its middle slice. -/
theorem exists_local_smooth_circle_lift {U : Set ℝ} (hU : IsOpen U)
    {C S : ℝ → M → ℝ}
    (hc : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry C) (U ×ˢ univ))
    (hs : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry S) (U ×ˢ univ))
    (hmod : ∀ t ∈ U, ∀ x, (C t x) ^ 2 + (S t x) ^ 2 = 1)
    {t : ℝ} (ht : t ∈ U) (x : M) {f : M → ℝ} (hf : ContinuousAt f x)
    (hfC : ∀ y, Real.cos (f y) = C t y) (hfS : ∀ y, Real.sin (f y) = S t y) :
    ∃ (V : Set ℝ) (O : TopologicalSpace.Opens M) (u : ℝ → M → ℝ),
      IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧ x ∈ O ∧ EqOn (u t) f O ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (V ×ˢ (O : Set M)) ∧
      ∀ r ∈ V, ∀ y ∈ O, Real.cos (u r y) = C r y ∧ Real.sin (u r y) = S r y := by
  let θ := f x
  let A := fun z : ℝ × M => C z.1 z.2 * Real.cos θ + S z.1 z.2 * Real.sin θ
  let B := fun z : ℝ × M => S z.1 z.2 * Real.cos θ - C z.1 z.2 * Real.sin θ
  have hA : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ A (U ×ˢ univ) :=
    (hc.mul contMDiffOn_const).add (hs.mul contMDiffOn_const)
  have hB : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ B (U ×ˢ univ) :=
    (hs.mul contMDiffOn_const).sub (hc.mul contMDiffOn_const)
  have hp : 0 < A (t,x) := by
    dsimp only [A,θ]
    rw [← hfC,← hfS]
    nlinarith [Real.sin_sq_add_cos_sq (f x)]
  have hnp := (hA.contMDiffAt (x := (t,x))
    ((hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)).continuousAt
  obtain ⟨V,W,hV,htV,hW,hxW,hVW⟩ := mem_nhds_prod_iff'.mp (hnp.eventually_const_lt hp)
  let V' := V ∩ U
  let u := fun r y => θ+Real.arctan (B (r,y)/A (r,y))
  have hδ : ∀ᶠ y in 𝓝 x, f y - θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    have hz : f x - θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
      rw [show f x - θ = 0 from sub_self _]
      exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    have h := (hf.sub continuousAt_const).eventually_mem (isOpen_Ioo.mem_nhds hz)
    exact h
  obtain ⟨Y,hYW,hY,hxY⟩ := mem_nhds_iff.mp hδ
  let O' : TopologicalSpace.Opens M := ⟨W ∩ Y,hW.inter hY⟩
  have hsub : V' ×ˢ (O' : Set M) ⊆ U ×ˢ univ := fun _ h => ⟨h.1.2,mem_univ _⟩
  have hpos (z : ℝ × M) (h : z ∈ V' ×ˢ (O' : Set M)) : 0 < A z :=
    hVW ⟨h.1.1,h.2.1⟩
  refine ⟨V',O',u,hV.inter hU,⟨htV,ht⟩,inter_subset_right,⟨hxW,hxY⟩,?_,?_,?_⟩
  · intro y hy
    have h := hYW hy.2
    change θ + Real.arctan (B (t,y)/A (t,y)) = f y
    have he : B (t,y)/A (t,y) = Real.tan (f y - θ) := by
      dsimp only [B,A]
      rw [← hfC,← hfS,Real.tan_eq_sin_div_cos,Real.sin_sub,Real.cos_sub]
    rw [he,Real.arctan_tan h.1 h.2]
    ring
  · exact contMDiffOn_const.add (Real.contDiff_arctan.contMDiff.comp_contMDiffOn
      ((hB.mono hsub).div₀ (hA.mono hsub) (fun z hz => (hpos z hz).ne')))
  · intro r hr y hy
    exact rotated_circle_angle (hmod r hr.2 y) (hpos (r,y) ⟨hr,hy⟩)

end BryantBlueprint.SphericalEnd
