import DifferentialGeometry.Topology.Manifold.Diffeomorph.CompactTranslation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth neck reparameterization with exact dilations in both marked end collars. -/

noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.FourManifold

private theorem exists_outward_neck_dilation {a b α β : ℝ} (ha : 0 < a) (hab : 2 * a < b)
    (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ d : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono d ∧
      (∀ x ≤ 2 * a, d x = α * x) ∧ (∀ x ≥ b, d x = β * x) := by
  let θ (x : ℝ) := Real.smoothTransition ((x - 2*a)/(b-2*a))
  have hden : 0 < b-2*a := sub_pos.mpr hab
  have hβ := hα.trans_le hαβ
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hθ₀ (x : ℝ) : 0 ≤ θ x := Real.smoothTransition.nonneg _
  have hleft (x : ℝ) (hx : x ≤ 2*a) : θ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  have hright (x : ℝ) (hx : b ≤ x) : θ x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hden).mpr (by linarith))
  have hm : Monotone θ := fun x y h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hden.le)
  let w (x : ℝ) := x*θ x
  have hw : ContDiff ℝ ∞ w := contDiff_id.mul hθ
  have hmono : Monotone w := by
    intro x y hxy
    by_cases hy : y ≤ 0
    · simp [w,hleft x (by linarith),hleft y (by linarith)]
    by_cases hx : x ≤ 0
    · change x*θ x ≤ y*θ y
      rw [hleft x (by linarith),mul_zero]
      exact mul_nonneg (by linarith) (hθ₀ y)
    exact mul_le_mul hxy (hm hxy) (hθ₀ x) (by linarith)
  let f (x : ℝ) := α*x+(β-α)*w x
  have hf : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).add (contDiff_const.mul hw)
  have hder (x : ℝ) : HasDerivAt f (α + (β-α)*deriv w x) x := by
    simpa [f,Pi.add_def] using ((hasDerivAt_id x).const_mul α).add
      (((hw.differentiable (by norm_num)) x).hasDerivAt.const_mul (β-α))
  have hpos (x : ℝ) : 0 < α+(β-α)*deriv w x :=
    add_pos_of_pos_of_nonneg hα (mul_nonneg (sub_nonneg.mpr hαβ) hmono.deriv_nonneg)
  have hstrict : StrictMono f := strictMono_of_deriv_pos
    (fun x => (hder x).deriv ▸ hpos x)
  have h₀ (x : ℝ) (hx : x ≤ 2*a) : f x = α*x := by simp [f,w,hleft x hx]
  have h₁ (x : ℝ) (hx : b ≤ x) : f x = β*x := by simp only [f,w,hright x hx,mul_one]; ring
  have hsur : Surjective f := by
    intro y
    let l := min (2*a) (y/α)
    let u := max b (y/β)
    have hl : l ≤ 2*a := min_le_left ..
    have hu : b ≤ u := le_max_left ..
    have hl' := (le_div_iff₀ hα).mp (show l ≤ y/α from min_le_right ..)
    have hu' := (div_le_iff₀ hβ).mp (show y/β ≤ u from le_max_right ..)
    have hbetween : y ∈ Icc (f l) (f u) := by
      rw [h₀ l hl,h₁ u hu]
      constructor <;> nlinarith only [hl',hu']
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (hl.trans (hab.le.trans hu))
      hf.continuous.continuousOn hbetween
    exact ⟨x,hx⟩
  let e := (hstrict.orderIsoOfSurjective f hsur).toHomeomorph
  have he : (e : ℝ → ℝ) = f := rfl
  have hi : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun x => (hpos x).ne')
    (by simpa only [he] using hder) (by simpa only [he] using hf)
  exact ⟨⟨e.toEquiv,hf.contMDiff,hi.contMDiff⟩,hstrict,h₀,h₁⟩

/-- The ratio of the two neck lengths may be arbitrary. For each normalized collar parameter
the smooth line diffeomorphism preserves it exactly at both ends. -/
theorem exists_matching_neck_dilations {a b c d : ℝ} (ha : 0 < a) (hab : 2 * a < b)
    (hc : 0 < c) (hcd : 2 * c < d) :
    ∃ F : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono F ∧
      (∀ t ≤ 2, F (a * t) = c * t) ∧ (∀ t ≥ 1, F (b * t) = d * t) := by
  have hb : 0 < b := by linarith
  have hd : 0 < d := by linarith
  have forward {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : 2*a < b)
      (h : c/a ≤ d/b) : ∃ F : ℝ ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ ℝ, StrictMono F ∧
        (∀ t ≤ 2, F (a*t) = c*t) ∧ (∀ t ≥ 1, F (b*t) = d*t) := by
    obtain ⟨F,hm,h₀,h₁⟩ := exists_outward_neck_dilation ha hab (div_pos hc ha) h
    refine ⟨F,hm,fun t ht => ?_,fun t ht => ?_⟩
    · rw [h₀ _ (by nlinarith [mul_le_mul_of_nonneg_left ht ha.le])]
      field_simp
    · rw [h₁ _ (by nlinarith [mul_le_mul_of_nonneg_left ht hb.le])]
      field_simp
  rcases le_total (c/a) (d/b) with h | h
  · exact forward ha hb hc hab h
  have h' : a/c ≤ b/d := by
    rw [div_le_div_iff₀ hc hd]
    simpa only [mul_comm] using (div_le_div_iff₀ hb ha).mp h
  obtain ⟨F,hm,h₀,h₁⟩ := forward hc hd ha hcd h'
  refine ⟨F.symm,?_,fun t ht => ?_,fun t ht => ?_⟩
  · intro x y hxy
    apply hm.lt_iff_lt.mp
    simpa using hxy
  · rw [← h₀ t ht,F.symm_apply_apply]
  · rw [← h₁ t ht,F.symm_apply_apply]

end DifferentialGeometry.FourManifold
