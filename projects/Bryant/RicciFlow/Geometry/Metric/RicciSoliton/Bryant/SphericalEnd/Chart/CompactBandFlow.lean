/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.PotentialHeight
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import DifferentialGeometry.Geometry.Gradient.Normalized
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Normal flow on a regular exterior with compact potential bands

The regular locus of an orbifold may be incomplete. Completeness of its
exterior normal flow follows instead by cutting off on compact potential
bands. The bound on the change of potential prevents any trajectory from
reaching the outer cutoff in the specified time interval. The compact-cutoff
argument adapts Qin’s proof in `DifferentialGeometry.Analysis.ODE.LinearGrowthComplete`,
using the potential variation in place of radial distance.
-/

noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE DifferentialGeometry.Analysis.Calculus
namespace BryantBlueprint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private theorem exists_curve_of_compact_bands
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a : ℝ}
    (hK : ∀ b : ℝ, IsCompact (f ⁻¹' Icc a b))
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯) (hzero : ∀ y, f y ≤ a → X y = 0)
    (hrate : ∀ y, |mvfderiv (I := I) f y (X y)| ≤ 1)
    (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo
    (X.contMDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)) x).mpr
  intro T
  let b := f x + |T|
  obtain ⟨χ,hχ,hχc,hχone,_,hχrange⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (hK b) isOpen_univ (subset_univ _)
  let W : Cₛ^∞⟮I; E, TangentSpace I⟯ :=
    ⟨fun y => χ y • X y,hχ.smul_section X.contMDiff⟩
  have hWc : IsCompact (tsupport W) := by
    change HasCompactSupport (fun y : M => χ y • X y)
    exact hχc.smul_right
  obtain ⟨γ,hγ₀,hγ⟩ := exists_globalIntegralCurve_of_compactSupport W W.contMDiff hWc x
  let u (t : ℝ) := f (γ t)
  have hd (t : ℝ) : HasDerivAt u (χ (γ t) * mvfderiv (I := I) f (γ t) (X (γ t))) t := by
    apply (hasDerivAt_comp_mfderiv_along I f γ t
      (hf.mdifferentiableAt (by simp)) (hγ t).mdifferentiableAt).congr_deriv
    have hvel : mfderiv 𝓘(ℝ) I γ t (realTangentOne t) = W (γ t) := by
      rw [(hγ t).mfderiv]
      exact one_smul ℝ _
    rw [hvel]
    change mfderiv I 𝓘(ℝ) f (γ t) (χ (γ t) • X (γ t)) = _
    rw [map_smul]
    rfl
  have hrate' (t : ℝ) : ‖deriv u t‖ ≤ 1 := by
    rw [(hd t).deriv,Real.norm_eq_abs,abs_mul]
    have hχt := hχrange (mem_range_self (γ t))
    rw [abs_of_nonneg hχt.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχt.2).trans (hrate (γ t))
  refine ⟨γ,hγ₀,?_⟩
  intro t ht
  have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ : t ∈ (univ : Set ℝ)) => (hd t).differentiableAt)
    (fun t _ => hrate' t) convex_univ (mem_univ (0 : ℝ)) (mem_univ t)
  have hup : f (γ t) ≤ b := by
    simp only [one_mul,Real.norm_eq_abs,sub_zero] at hdiff
    change |f (γ t) - f (γ 0)| ≤ |t| at hdiff
    rw [hγ₀] at hdiff
    have hb := (abs_le.mp hdiff).2
    have htT := (abs_lt.mpr ht).le.trans (le_abs_self T)
    dsimp [b]
    linarith
  have hmatch : W (γ t) = X (γ t) := by
    by_cases hl : f (γ t) ≤ a
    · change χ (γ t) • X (γ t) = X (γ t)
      rw [hzero _ hl,smul_zero]
    · have hmem : γ t ∈ f ⁻¹' Icc a b := ⟨(lt_of_not_ge hl).le,hup⟩
      have h₁ : χ (γ t) = 1 :=
        (eventually_nhdsSet_iff_forall.mp hχone (γ t) hmem).self_of_nhds
      change χ (γ t) • X (γ t) = X (γ t)
      rw [h₁,one_smul]
  have hder := hγ t
  rw [hmatch] at hder
  exact hder.hasMFDerivWithinAt

/-- On a possibly incomplete regular exterior, compact potential bands and
regularity above `a` give a complete smooth flow equal to the normalized
gradient beyond `a+1`. -/
theorem exists_normalFlow_of_compact_bands
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a : ℝ}
    (hK : ∀ b : ℝ, IsCompact (f ⁻¹' Icc a b)) (hreg : ∀ x, a < f x → 0 < normGradSqFun g f x) :
    ∃ (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
      (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X),
      (∀ x, a + 1 < f x → X x = Gradient.normalizedGradient g f x) ∧
      ∀ y, a + 1 < f y → ∀ b, a + 1 < b → f (curveAt X hcomplete y (b - f y)) = b := by
  let G := normGradSqFun g f
  let χ (x : M) := Real.smoothTransition (f x - a)
  let d (x : M) := G x + (1 - χ x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (hf.sub contMDiff_const)
  have hG := normGradSqFun_contMDiff g hf
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := hG.add (contMDiff_const.sub hχ)
  have hpos (x : M) : 0 < d x := by
    dsimp only [d]
    by_cases h : a < f x
    · exact add_pos_of_pos_of_nonneg (hreg _ h) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    · have hc : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hc,sub_zero]
      linarith [show 0 ≤ G x from normGradSqFun_nonneg g f x]
  let X : Cₛ^∞⟮I; E, TangentSpace I⟯ := ⟨fun x => (χ x / d x) • gradFun g f x,
    (hχ.mul (hd.inv₀ (fun x => (hpos x).ne'))).smul_section
      (WithBoundary.gradFun_contMDiff_total g hf)⟩
  have hunit (x : M) (hx : a + 1 < f x) : X x = Gradient.normalizedGradient g f x := by
    have hc : χ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    change (χ x / (G x + (1 - χ x))) • gradFun g f x = (G x)⁻¹ • gradFun g f x
    rw [hc,sub_self,add_zero,one_div]
  have hzero (x : M) (hx : f x ≤ a) : X x = 0 := by
    have hc : χ x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)
    change (χ x / d x) • gradFun g f x = 0
    rw [hc,zero_div,zero_smul]
  have hrate (x : M) : |mvfderiv (I := I) f x (X x)| ≤ 1 := by
    change abs (α := ℝ) (mfderiv I 𝓘(ℝ) f x ((χ x / d x) • gradFun g f x)) ≤ 1
    rw [map_smul, ← inner_gradFun]
    change |χ x / d x * G x| ≤ 1
    have hg₀ : 0 ≤ G x := normGradSqFun_nonneg g f x
    have hχ₀ : 0 ≤ χ x := Real.smoothTransition.nonneg _
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hχ₀ (hpos x).le) hg₀),div_mul_eq_mul_div,
      div_le_one (hpos x)]
    apply (mul_le_of_le_one_left hg₀ (Real.smoothTransition.le_one _)).trans
    exact le_add_of_nonneg_right (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  let hcomplete := exists_curve_of_compact_bands f hf hK X hzero hrate
  refine ⟨X,hcomplete,hunit,?_⟩
  have hspeed (x : M) (hx : a + 1 < f x) : mfderiv I 𝓘(ℝ) f x (X x) = (1 : ℝ) := by
    rw [hunit x hx]
    apply Gradient.mfderiv_normalizedGradient
    intro hz
    exact (hreg x (by linarith)).ne' (normGradSqFun_eq_zero_iff.mpr hz)
  intro y hy b hb
  have hγ := curveAt_integralCurve X hcomplete y
  have hz := curveAt_zero X hcomplete y
  have h := integralCurve_height_eq_add (hf.mdifferentiable (by simp)) hspeed hγ
    (by rwa [hz]) (t := b - f y) (by rw [hz]; linarith)
  simpa only [hz,add_sub_cancel] using h

end BryantBlueprint
