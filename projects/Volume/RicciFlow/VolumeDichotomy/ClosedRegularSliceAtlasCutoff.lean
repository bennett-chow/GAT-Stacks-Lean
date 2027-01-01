/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusCutoff
import DifferentialGeometry.Topology.Manifold.OpenFunctionExtension

/-! # A single spatial cutoff from compatible local radius bounds

The extended radius is evaluated on the whole slice. The distance control
may use a different open submanifold around each point. All patches are chosen
before the smoothing tolerance. The same universal gradient constant works on
disconnected slices and on components of infinite radius.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Manifold TopologicalSpace
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Local unit distance bounds in the intrinsic metrics of open neighborhoods
allow global smooth approximation with bounded differential on the slice. -/
theorem closedRegularSlice_smooth_approximation_from_patch_distances
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (localBound : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ ∀ a b : U,
      edist (f a) (f b) ≤ riemannianEDistOf (g.restrictOpen U) a b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x - f x| ≤ δ) ∧
      ∀ x (v : TangentSpace I x), |mvfderiv I u x v| ≤ 6 * Real.sqrt (g.inner x v v) := by
  rw [show (6 : ℝ) = 5 + 1 by norm_num]
  apply exists_contMDiff_approx_with_mvfderiv_bound_of_local g f 5 _ hδ
  intro x
  obtain ⟨U, hx, bound⟩ := localBound x
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace H U
  refine ⟨U, U.isOpen, hx, ?_⟩
  intro ε hε
  obtain ⟨u, smooth, near, der⟩ := Closing.splittingTrajectory_global_lipschitz_smoothing
    (g.restrictOpen U) (fun z : U => f z.val) 1 (by simpa using bound) hε
  let v := (Subtype.val : U → M).extend u (fun _ => 0)
  have eq (z : U) : v (z : M) = u z := Subtype.val_injective.extend_apply _ _ z
  have sv : ContMDiffOn I 𝓘(ℝ) ∞ v U := by
    have h := contMDiffOn_extend_from_open U u (fun _ : M => (0 : ℝ)) isOpen_univ smooth.contMDiffOn
    have image : (Subtype.val : U → M) '' (univ : Set U) = U := by
      rw [image_univ, Subtype.range_coe]
    simpa only [image] using h
  refine ⟨v, sv, ?_, ?_⟩
  · intro y hy
    rw [eq ⟨y, hy⟩]
    exact near ⟨y, hy⟩
  · intro y hy w
    let z : U := ⟨y, hy⟩
    have e := mvfderiv_extend_from_open U u (fun _ : M => (0 : ℝ)) smooth z w
    rw [mfderiv_subtype_val_apply (I := I) U z w] at e
    change |mvfderiv I v (z : M) w| ≤ _
    rw [show mvfderiv I v (z : M) w = mvfderiv I u z w from e]
    calc
      _ ≤ 5 * Real.sqrt ((g.restrictOpen U).inner z w w) := by
        simpa only [NNReal.coe_one, mul_one, show (4 : ℝ) + 1 = 5 by norm_num] using der z w
      _ = _ := congrArg (fun c : ℝ => 5 * Real.sqrt c)
        (SmoothRiemannianMetric.restrictOpen_inner g U z w w)

/-- One smooth cutoff has both exact plateaus for the physical extended radius.
A unit additive radius bound in a neighborhood of each point suffices. -/
theorem closedRegularSlice_exists_smooth_cutoff_of_local_radius_bounds
    (g : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞)
    (localBound : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ ∀ y z : U,
      R y ≤ R z + riemannianEDistOf (g.restrictOpen U) y z)
    (r : ℝ) (hr : 0 < r) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
      (∀ x, ENNReal.ofReal (2 * r) ≤ R x → χ x = 1) ∧
      ∀ x, Real.sqrt (normGradSqFun g χ x) ≤
        (12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound) / r := by
  let cap := ENNReal.ofReal (2*r)
  let f (x : M) := (min (R x) cap).toReal
  have pieces (x : M) : ∃ U : Opens M, x ∈ U ∧ ∀ y z : U,
      edist (f y) (f z) ≤ riemannianEDistOf (g.restrictOpen U) y z := by
    obtain ⟨U, hx, b⟩ := localBound x
    exact ⟨U, hx, closedRadius_edist_capped_toReal_le (fun z : U => R z)
      (riemannianEDistOf (g.restrictOpen U)) (riemannianEDistOf_comm _) b (2*r)⟩
  obtain ⟨u, su, approx, du⟩ := closedRegularSlice_smooth_approximation_from_patch_distances
    g f pieces (show 0 < r/8 by positivity)
  let a := 5*r/4
  let b := 7*r/4
  have hab : a < b := by dsimp [a,b]; linarith
  let T (z : ℝ) := 1 - Real.smoothCutoff a b z
  have st : ContDiff ℝ ∞ T := contDiff_const.sub (Real.contDiff_smoothCutoff _ _)
  let D := Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have hD : 0 < D := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1
  refine ⟨T ∘ u, st.contMDiff.comp su, ?_, ?_, ?_, ?_⟩
  · intro x
    have z := Real.smoothCutoff_mem_Icc a b (u x)
    change 1 - Real.smoothCutoff a b (u x) ∈ Icc 0 1
    constructor <;> linarith [z.1, z.2]
  · intro x hx
    have fx : f x ≤ r := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left (R x) cap).trans hx)).trans_eq (ENNReal.toReal_ofReal hr.le)
    have ux : u x ≤ a := by dsimp [a]; linarith [(abs_le.mp (approx x)).2]
    change 1 - Real.smoothCutoff a b (u x) = 0
    rw [Real.smoothCutoff_eq_one hab ux, sub_self]
  · intro x hx
    have fx : f x = 2*r := by
      change (min (R x) cap).toReal = 2*r
      rw [min_eq_right hx, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]
    have ux : b ≤ u x := by dsimp [b]; linarith [(abs_le.mp (approx x)).1]
    change 1 - Real.smoothCutoff a b (u x) = 1
    rw [Real.smoothCutoff_eq_zero hab ux, sub_zero]
  · intro x
    have gradient : Real.sqrt (normGradSqFun g u x) ≤ 6 := by
      let v := gradientFun g u x
      have bound := du x v
      have flat : mvfderiv I u x v = g.inner x v v := by rw [inner_gradientFun]
      rw [flat, abs_of_nonneg (metric_inner_self_nonneg g x v)] at bound
      change Real.sqrt (g.inner x v v) ≤ 6
      nlinarith [Real.sq_sqrt (metric_inner_self_nonneg g x v), Real.sqrt_nonneg (g.inner x v v)]
    have dT : deriv T (u x) = -deriv (Real.smoothCutoff a b) (u x) := by
      simpa only [T, Pi.sub_def, zero_sub] using ((hasDerivAt_const (u x) (1 : ℝ)).sub
        ((Real.contDiff_smoothCutoff a b).differentiable (by simp) (u x)).hasDerivAt).deriv
    have dmax := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).2 a b hab (u x)
    change Real.sqrt (normGradSqFun g (fun y => T (u y)) x) ≤ _
    rw [sqrt_normGradSqFun_comp g (su.mdifferentiable (by simp) x)
      (st.differentiable (by simp) (u x)),
      dT, abs_neg]
    refine (mul_le_mul dmax gradient (Real.sqrt_nonneg _)
      (div_nonneg hD.le (sub_pos.mpr hab).le)).trans_eq ?_
    change D / (b-a) * 6 = (12*D) / r
    rw [show b-a = r/2 by dsimp [a,b]; ring]
    field_simp
    norm_num

end RicciFlow.VolumeDichotomy
