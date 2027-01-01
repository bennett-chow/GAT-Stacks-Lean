import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Uniform two-jet convergence under a continuous linear map -/
noncomputable section
open Filter Set
open scoped Topology
namespace IndexTheory
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private local instance : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := F)

private local instance : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := F)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] F)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] F)

private local instance : NormedAddCommGroup ((E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ ((E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) := Prod.normedSpace

private local instance : NormedAddCommGroup (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) := Prod.normedSpace

private local instance : NormedAddCommGroup (E →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := G)

private local instance : NormedSpace ℝ (E →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := G)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] G)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] G)

private local instance : NormedAddCommGroup ((E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ ((E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) := Prod.normedSpace

private local instance : NormedAddCommGroup (G × (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (G × (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) := Prod.normedSpace

private theorem norm_secondDerivative (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

private theorem twoJet_comp_dist_le (L : F →L[ℝ] G) (f : E → F) (B : F) (x : E)
    (hf : ContDiffAt ℝ 2 f x) :
    dist (L B, (0 : E →L[ℝ] G), (0 : E →L[ℝ] E →L[ℝ] G))
      (L (f x), fderiv ℝ (L ∘ f) x, fderiv ℝ (fderiv ℝ (L ∘ f)) x) ≤
    ‖L‖ * dist (B, (0 : E →L[ℝ] F), (0 : E →L[ℝ] E →L[ℝ] F))
      (f x, fderiv ℝ f x, fderiv ℝ (fderiv ℝ f) x) := by
  have h0 : dist (L B) (L (f x)) ≤ ‖L‖ * dist B (f x) :=
    L.lipschitzWith.dist_le_mul B (f x)
  have h1 : ‖fderiv ℝ (L ∘ f) x‖ ≤ ‖L‖ * ‖fderiv ℝ f x‖ := by
    rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one]
    rw [L.iteratedFDeriv_comp_left hf (by norm_num)]
    exact L.norm_compContinuousMultilinearMap_le _
  have h2 : ‖fderiv ℝ (fderiv ℝ (L ∘ f)) x‖ ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
    rw [norm_secondDerivative, norm_secondDerivative]
    rw [L.iteratedFDeriv_comp_left hf (by norm_num)]
    exact L.norm_compContinuousMultilinearMap_le _
  simp only [Prod.dist_eq,dist_zero_left]
  apply max_le
  · exact h0.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  · apply max_le
    · exact h1.trans (mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
    · exact h2.trans (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

/-- A fixed continuous linear coefficient map preserves uniform convergence
of complete two-jets to a constant zero-derivative jet. -/
theorem tendstoUniformlyOn_twoJet_clm_comp {ι : Type*} {l : Filter ι} {s : Set E}
    (L : F →L[ℝ] G) (f : ι → E → F) (B : F)
    (hf : ∀ n x, x ∈ s → ContDiffAt ℝ 2 (f n) x)
    (hlim : TendstoUniformlyOn
      (fun n x => (f n x, fderiv ℝ (f n) x, fderiv ℝ (fderiv ℝ (f n)) x))
      (fun _ => (B,0,0)) l s) :
    TendstoUniformlyOn
      (fun n x => (L (f n x), fderiv ℝ (L ∘ f n) x, fderiv ℝ (fderiv ℝ (L ∘ f n)) x))
      (fun _ => (L B,0,0)) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  have hc : 0 < ‖L‖ + 1 := by positivity
  filter_upwards [hlim (ε / (‖L‖ + 1)) (div_pos hε hc)] with n hn
  intro x hx
  have h := twoJet_comp_dist_le L (f n) B x (hf n x hx)
  apply h.trans_lt
  calc
    ‖L‖ * dist (B,0,0) (f n x,fderiv ℝ (f n) x,fderiv ℝ (fderiv ℝ (f n)) x) ≤
        (‖L‖ + 1) * dist (B,0,0) (f n x,fderiv ℝ (f n) x,fderiv ℝ (fderiv ℝ (f n)) x) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < (‖L‖ + 1) * (ε / (‖L‖ + 1)) := mul_lt_mul_of_pos_left (hn x hx) hc
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hc)

end IndexTheory
