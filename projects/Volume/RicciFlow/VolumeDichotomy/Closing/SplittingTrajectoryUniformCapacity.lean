/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryLocalSmoothing
import RicciFlow.Analysis.Calculus.SmoothCutoffBounds
import RicciFlow.Geometry.Operator.Gradient.SqrtBound

/-! # Global regular-radius cutoff smoothing without completeness

This is the noncompact spatial smoothing step in Bamler III v2,
`Lem_eta_r_on_RR_b`. Only the actual intrinsic Lipschitz phase is required.
Compactness is required later of the cutoff times the test, not of this cutoff.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
/-- A literal scalar constant independent of every manifold, metric and slice. -/
def splittingTrajectorySpatialCutoffConstant : ℝ :=
  10 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound

/-- Positivity of the literal universal spatial smoothing constant. -/
theorem splittingTrajectorySpatialCutoffConstant_pos :
    0 < splittingTrajectorySpatialCutoffConstant := by
  exact mul_pos (by norm_num) (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A global smooth cutoff retains both exact plateaus and a universal
spatial gradient bound, without any compact support or completeness premise. -/
theorem splittingTrajectory_exists_uniform_capacity_cutoff
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (L : ℝ≥0) (hL : 1 ≤ (L : ℝ))
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧
      tsupport χ ⊆ tsupport f ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, f x ≤ 0 → χ x = 0) ∧ (∀ x, 1 ≤ f x → χ x = 1) ∧
      ∀ x, Real.sqrt (normGradSqFun g χ x) ≤ splittingTrajectorySpatialCutoffConstant * L := by
  let D := Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have hD : 0 < D := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1
  have hder := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).2
  obtain ⟨h, hh, herr, hdh⟩ := splittingTrajectory_global_lipschitz_smoothing g f L
    (ε := 1 / 8) hf (by norm_num)
  let ψ : ℝ → ℝ := fun z => 1 - Real.smoothCutoff (1 / 4) (3 / 4) z
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.sub (Real.contDiff_smoothCutoff _ _)
  let χ : M → ℝ := fun x => ψ (h x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := hψ.contMDiff.comp hh
  have hzero (x : M) (hx : f x ≤ 0) : χ x = 0 := by
    have hab := (abs_le.mp (herr x)).2
    have hx' : h x ≤ 1 / 4 := by linarith
    dsimp only [χ, ψ]
    rw [Real.smoothCutoff_eq_one (by norm_num) hx', sub_self]
  have hs : tsupport χ ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    by_contra hn
    exact hx (hzero x (le_of_eq (Function.notMem_support.mp hn)))
  refine ⟨χ, hχ, hs, ?_, hzero, ?_, ?_⟩
  · intro x
    have hr := Real.smoothCutoff_mem_Icc (1 / 4) (3 / 4) (h x)
    change 1 - Real.smoothCutoff (1 / 4) (3 / 4) (h x) ∈ Icc 0 1
    constructor <;> linarith [hr.1, hr.2]
  · intro x hx
    have hab := (abs_le.mp (herr x)).1
    have hx' : 3 / 4 ≤ h x := by linarith
    dsimp only [χ, ψ]
    rw [Real.smoothCutoff_eq_zero (by norm_num) hx', sub_zero]
  · intro x
    have hhgrad : Real.sqrt (normGradSqFun g h x) ≤ 5 * L := by
      let v := gradientFun g h x
      have hdir := hdh x v
      have hflat : mvfderiv I h x v = g.inner x v v := by
        rw [inner_gradientFun]
      rw [hflat, abs_of_nonneg (metric_inner_self_nonneg g x v)] at hdir
      have hsq := Real.sq_sqrt (metric_inner_self_nonneg g x v)
      change Real.sqrt (g.inner x v v) ≤ 5 * L
      have hn := Real.sqrt_nonneg (g.inner x v v)
      nlinarith
    have hψder : |deriv ψ (h x)| ≤ 2 * D := by
      have hd := hder (1 / 4) (3 / 4) (by norm_num) (h x)
      have he : deriv ψ (h x) = -deriv (Real.smoothCutoff (1 / 4) (3 / 4)) (h x) := by
        have heq : ψ = (fun _ : ℝ => (1 : ℝ)) -
            Real.smoothCutoff (1 / 4) (3 / 4) := by
          funext z
          rfl
        rw [heq]
        simpa only [zero_sub] using ((hasDerivAt_const (h x) (1 : ℝ)).sub
          ((Real.contDiff_smoothCutoff _ _).differentiable (by simp) (h x)).hasDerivAt).deriv
      rw [he, abs_neg]
      calc
        _ ≤ D / ((3 / 4) - (1 / 4)) := hd
        _ = 2 * D := by ring
    change Real.sqrt (normGradSqFun g (fun x => ψ (h x)) x) ≤ _
    rw [sqrt_normGradSqFun_comp g (hh.mdifferentiable (by simp) x)
      (hψ.differentiable (by simp) (h x))]
    calc
      _ ≤ (2 * D) * (5 * L) := mul_le_mul hψder hhgrad
        (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [splittingTrajectorySpatialCutoffConstant, D]
        ring


/-- One universal constant produces the radius cutoff at every sufficiently
small scale. The input is the actual intrinsic coefficient-one radius law. -/
theorem splittingTrajectory_exists_uniform_spatial_radius_cutoff
    (g : SmoothRiemannianMetric I M) (ρ : M → ℝ)
    (hρ : ∀ x y, edist (ρ x) (ρ y) ≤ riemannianEDistOf g x y)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, ρ x ≤ r → η x = 0) ∧ (∀ x, 2 * r ≤ ρ x → η x = 1) ∧
      ∀ x, Real.sqrt (normGradSqFun g η x) ≤ splittingTrajectorySpatialCutoffConstant / r := by
  let L : ℝ≥0 := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
  let T : ℝ → ℝ := fun z => (z - r) / r
  have hT : LipschitzWith L T := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change |(a-r)/r - (b-r)/r| ≤ r⁻¹ * |a-b|
    rw [← sub_div, show a-r-(b-r) = a-b by ring, abs_div, abs_of_pos hr]
    rw [div_eq_mul_inv, mul_comm]
  have hphase : ∀ x y,
      edist (T (ρ x)) (T (ρ y)) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    exact (hT (ρ x) (ρ y)).trans (mul_le_mul_right (hρ x y) _)
  have hL : 1 ≤ (L : ℝ) := (one_le_inv₀ hr).2 hr1
  obtain ⟨η, hη, _hs, hrange, hzero, hone, hgrad⟩ :=
    splittingTrajectory_exists_uniform_capacity_cutoff g (T ∘ ρ) L hL hphase
  refine ⟨η, hη, hrange, ?_, ?_, ?_⟩
  · intro x hx
    apply hzero
    change (ρ x - r) / r ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le
  · intro x hx
    apply hone
    change 1 ≤ (ρ x-r)/r
    apply (le_div_iff₀ hr).2
    linarith
  · intro x
    have hg := hgrad x
    change Real.sqrt (normGradSqFun g η x) ≤ splittingTrajectorySpatialCutoffConstant * r⁻¹ at hg
    simpa only [div_eq_mul_inv] using hg

/-- The native finite-anchor radius alternative also covers the all-infinite
case. The same actual extended radius controls both exact plateaus. -/
theorem splittingTrajectory_exists_uniform_extended_radius_cutoff
    (g : SmoothRiemannianMetric I M) (ρ : M → ℝ≥0∞)
    (hfinite : ∀ x₀, ρ x₀ ≠ ⊤ → (∀ x, ρ x ≠ ⊤) ∧
      ∀ x y, edist ((ρ x).toReal) ((ρ y).toReal) ≤ riemannianEDistOf g x y)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, ρ x ≤ ENNReal.ofReal r → η x = 0) ∧
      (∀ x, ENNReal.ofReal (2 * r) ≤ ρ x → η x = 1) ∧
      ∀ x, Real.sqrt (normGradSqFun g η x) ≤ splittingTrajectorySpatialCutoffConstant / r := by
  classical
  by_cases hall : ∀ x, ρ x = ⊤
  · refine ⟨fun _ => 1, contMDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, ?_,
      fun _ _ => rfl, ?_⟩
    · intro x hx
      rw [hall x] at hx
      exact False.elim (ENNReal.ofReal_ne_top (top_le_iff.mp hx))
    · intro x
      change Real.sqrt (g.inner x (gradientFun g (fun _ => 1) x)
        (gradientFun g (fun _ => 1) x)) ≤ _
      rw [gradientFun_const]
      simp only [map_zero, Real.sqrt_zero]
      exact div_nonneg splittingTrajectorySpatialCutoffConstant_pos.le hr.le
  · obtain ⟨x₀, hx₀⟩ := not_forall.mp hall
    obtain ⟨hfin, hlip⟩ := hfinite x₀ hx₀
    obtain ⟨η, hη, hrange, hzero, hone, hgrad⟩ :=
      splittingTrajectory_exists_uniform_spatial_radius_cutoff g (fun x => (ρ x).toReal)
        hlip r hr hr1
    refine ⟨η, hη, hrange, ?_, ?_, hgrad⟩
    · intro x hx
      apply hzero x
      simpa only [ENNReal.toReal_ofReal hr.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    · intro x hx
      apply hone x
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] using
        ENNReal.toReal_mono (hfin x) hx

end RicciFlow.VolumeDichotomy.Closing
