/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Second jets under postcomposition

The second jet is the existing value/first/curried-second derivative tuple.
Its continuous chain-rule action and exact product norms support compact-reference
tolerances for perturbing jets outside the reference image.
-/

noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The chain rule acting on a value, first derivative, and curried second derivative. -/
def secondJetComp (φ : F → G)
    (p : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) :
    G × (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G) :=
  (φ p.1, (fderiv ℝ φ p.1).comp p.2.1,
    (compL ℝ E F G (fderiv ℝ φ p.1)).comp p.2.2 +
      ((compL ℝ E F G).flip p.2.1).comp
        ((fderiv ℝ (fderiv ℝ φ) p.1).comp p.2.1))

/-- A twice continuously differentiable postcomposition acts continuously on second jets. -/
theorem continuousAt_secondJetComp {φ : F → G}
    {p : F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)}
    (hφ : ContDiffAt ℝ 2 φ p.1) : ContinuousAt (secondJetComp (E := E) φ) p := by
  have hd := hφ.fderiv_right (m := 1) (by norm_num)
  have hdd := hd.fderiv_right (m := 0) (by norm_num)
  have h₁ := hd.continuousAt.comp continuousAt_fst
  have h₂ := hdd.continuousAt.comp continuousAt_fst
  exact (hφ.continuousAt.comp continuousAt_fst).prodMk
    ((h₁.clm_comp continuousAt_snd.fst).prodMk
      (((compL ℝ E F G).continuous.continuousAt.comp h₁).clm_comp
        continuousAt_snd.snd |>.add
        ((((compL ℝ E F G).flip).continuous.continuousAt.comp
          continuousAt_snd.fst).clm_comp (h₂.clm_comp continuousAt_snd.fst))))

/-- The formal chain rule equals the actual second jet, using a neighborhood identity
for the first derivative before differentiating it. -/
theorem jet2_comp {φ : F → G} {f : E → F} {x : E}
    (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x) :
    jet2 (φ ∘ f) x = secondJetComp φ (jet2 f x) := by
  have hdφ := hφ.fderiv_right (m := 1) (by norm_num)
  have hdf := hf.fderiv_right (m := 1) (by norm_num)
  have hfirst : fderiv ℝ (φ ∘ f) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ φ (f y)).comp (fderiv ℝ f y) := by
    have hφnear := hf.continuousAt.tendsto.eventually (hφ.eventually (by norm_num))
    filter_upwards [hφnear, hf.eventually (by norm_num)] with y hyφ hyf
    exact fderiv_comp y (hyφ.differentiableAt (by norm_num))
      (hyf.differentiableAt (by norm_num))
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact fderiv_comp x (hφ.differentiableAt (by norm_num))
      (hf.differentiableAt (by norm_num))
  change fderiv ℝ (fderiv ℝ (φ ∘ f)) x = _
  rw [hfirst.fderiv_eq]
  change fderiv ℝ (fun y => ((fderiv ℝ φ ∘ f) y).comp (fderiv ℝ f y)) x = _
  rw [fderiv_clm_comp
    (hdφ.differentiableAt (by norm_num) |>.comp x (hf.differentiableAt (by norm_num)))
    (hdf.differentiableAt (by norm_num))]
  rw [fderiv_comp x (hdφ.differentiableAt (by norm_num))
    (hf.differentiableAt (by norm_num))]
  rfl

private theorem norm_isometry_comp (L : F →ₗᵢ[ℝ] G) (A : E →L[ℝ] F) :
    ‖L.toContinuousLinearMap.comp A‖ = ‖A‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg A)
    intro x
    simpa using A.le_opNorm x
  · apply opNorm_le_bound _ (norm_nonneg (L.toContinuousLinearMap.comp A))
    intro x
    simpa using (L.toContinuousLinearMap.comp A).le_opNorm x

private theorem fderiv_prodCLM {a : E → E →L[ℝ] F} {b : E → E →L[ℝ] G} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    fderiv ℝ (fun y => (a y).prod (b y)) x =
      (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap.comp
        ((fderiv ℝ a x).prod (fderiv ℝ b x)) := by
  let L : ((E →L[ℝ] F) × (E →L[ℝ] G)) →L[ℝ] E →L[ℝ] F × G :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap
  exact (L.hasFDerivAt.comp x (ha.hasFDerivAt.prodMk hb.hasFDerivAt)).fderiv

private theorem second_fderiv_prod {f : E → F} {g : E → G} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => (f y, g y))) x =
      (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap.comp
        ((fderiv ℝ (fderiv ℝ f) x).prod (fderiv ℝ (fderiv ℝ g) x)) := by
  have heq : fderiv ℝ (fun y => (f y, g y)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ f y).prod (fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact (hyf.differentiableAt (by norm_num)).fderiv_prodMk
      (hyg.differentiableAt (by norm_num))
  rw [heq.fderiv_eq]
  exact fderiv_prodCLM ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- Product second jets use exactly the maximum of the two factor discrepancies. -/
theorem norm_jet2_prod_sub {f f₀ : E → F} {g g₀ : E → G} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hf₀ : ContDiffAt ℝ 2 f₀ x)
    (hg : ContDiffAt ℝ 2 g x) (hg₀ : ContDiffAt ℝ 2 g₀ x) :
    ‖jet2 (fun y => (f y, g y)) x - jet2 (fun y => (f₀ y, g₀ y)) x‖ =
      max ‖jet2 f x - jet2 f₀ x‖ ‖jet2 g x - jet2 g₀ x‖ := by
  have hprod (A A₀ : E →L[ℝ] F) (B B₀ : E →L[ℝ] G) :
      A.prod B - A₀.prod B₀ = (A - A₀).prod (B - B₀) := by ext <;> rfl
  simp only [jet2, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    (hf.differentiableAt (by norm_num)).fderiv_prodMk (hg.differentiableAt (by norm_num)),
    (hf₀.differentiableAt (by norm_num)).fderiv_prodMk (hg₀.differentiableAt (by norm_num)),
    second_fderiv_prod hf hg, second_fderiv_prod hf₀ hg₀,
    ← ContinuousLinearMap.comp_sub, hprod, ContinuousLinearMap.opNorm_prod]
  rw [norm_isometry_comp]
  have hprod₂ (A A₀ : E →L[ℝ] E →L[ℝ] F) (B B₀ : E →L[ℝ] E →L[ℝ] G) :
      A.prod B - A₀.prod B₀ = (A - A₀).prod (B - B₀) := by ext <;> rfl
  simp only [hprod₂, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  ac_rfl

/-- Currying the last slot preserves the norm of a discrepancy, without regularity hypotheses. -/
theorem norm_iteratedFDeriv_fderiv_sub (n : ℕ) (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ g) x‖ =
      ‖iteratedFDeriv ℝ (n + 1) f x - iteratedFDeriv ℝ (n + 1) g x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem norm_iteratedFDeriv_zero_sub (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ = ‖f x - g x‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The existing curried second jet carries exactly the maximum of the three
standard multilinear derivative discrepancy norms. -/
theorem norm_jet2_sub_eq_max_iterated (f g : E → F) (x : E) :
    ‖jet2 f x - jet2 g x‖ = max ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖
      (max ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖
        ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖) := by
  change max ‖f x - g x‖ (max ‖fderiv ℝ f x - fderiv ℝ g x‖
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖) = _
  rw [← norm_iteratedFDeriv_zero_sub f g x,
    ← norm_iteratedFDeriv_zero_sub (fderiv ℝ f) (fderiv ℝ g) x,
    ← norm_iteratedFDeriv_zero_sub (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) x]
  simp only [norm_iteratedFDeriv_fderiv_sub]

private theorem norm_jet2_jet2_sub {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 4 f x) (hg : ContDiffAt ℝ 4 g x) :
    ‖jet2 (jet2 f) x - jet2 (jet2 g) x‖ =
      max ‖jet2 f x - jet2 g x‖ (max ‖jet2 (fderiv ℝ f) x - jet2 (fderiv ℝ g) x‖
        ‖jet2 (fderiv ℝ (fderiv ℝ f)) x - jet2 (fderiv ℝ (fderiv ℝ g)) x‖) := by
  have hd := hf.fderiv_right (m := 3) (by norm_num)
  have hdg := hg.fderiv_right (m := 3) (by norm_num)
  have hdd := hd.fderiv_right (m := 2) (by norm_num)
  have hddg := hdg.fderiv_right (m := 2) (by norm_num)
  change ‖jet2 (fun y => (f y, (fderiv ℝ f y, fderiv ℝ (fderiv ℝ f) y))) x -
    jet2 (fun y => (g y, (fderiv ℝ g y, fderiv ℝ (fderiv ℝ g) y))) x‖ = _
  rw [norm_jet2_prod_sub (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
    ((hd.of_le (by norm_num)).prodMk hdd) ((hdg.of_le (by norm_num)).prodMk hddg),
    norm_jet2_prod_sub (hd.of_le (by norm_num)) (hdg.of_le (by norm_num)) hdd hddg]

private theorem max_overlap (a b c d e : ℝ) :
    max (max a (max b c)) (max (max b (max c d)) (max c (max d e))) =
      max a (max b (max c (max d e))) := by
  grind

/-- The nested second jet uses exactly the original metric-independent derivatives
through order four, with no loss of constants and no fifth derivative. -/
theorem norm_jet2_jet2_sub_eq_max_iterated {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 4 f x) (hg : ContDiffAt ℝ 4 g x) :
    ‖jet2 (jet2 f) x - jet2 (jet2 g) x‖ =
      max ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖
      (max ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖
      (max ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖
      (max ‖iteratedFDeriv ℝ 3 f x - iteratedFDeriv ℝ 3 g x‖
        ‖iteratedFDeriv ℝ 4 f x - iteratedFDeriv ℝ 4 g x‖))) := by
  rw [norm_jet2_jet2_sub hf hg]
  simp only [norm_jet2_sub_eq_max_iterated, norm_iteratedFDeriv_fderiv_sub]
  exact max_overlap _ _ _ _ _

end DifferentialGeometry.Analysis
