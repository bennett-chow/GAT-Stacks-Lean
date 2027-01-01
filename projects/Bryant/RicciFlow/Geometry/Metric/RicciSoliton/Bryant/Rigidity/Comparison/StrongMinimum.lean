/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Strong
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # The elliptic strong minimum principle with a bounded drift

Applying the pinned parabolic strong maximum principle to an exponentially weighted
stationary function absorbs the zeroth-order coefficient. On an open neighborhood the
metric, gradient and Laplacian are restricted along the same inclusion. -/

set_option autoImplicit false
noncomputable section

open Bundle Manifold Filter Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace BryantComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A nonnegative smooth elliptic supersolution on a connected manifold which vanishes
at one point vanishes everywhere. The drift only needs to be bounded on compact subsets. -/
theorem strong_minimum [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x) (K : ℝ) (u : C^∞⟮I, M; ℝ⟯)
    (hX : ∀ s : Set M, IsCompact s → ∃ C ≥ 0, ∀ x ∈ s, g.inner x (X x) (X x) ≤ C)
    (hu : ∀ x, 0 ≤ u x)
    (hL : ∀ x, laplacian (LeviCivita g) g u x + g.inner x (X x) (gradientFun g u x) ≤ K * u x)
    (p : M) (hp : u p = 0) : ∀ y, u y = 0 := by
  let a (t : ℝ) := Real.exp (K * t)
  let U (t : ℝ) : M → ℝ := a t • (u : M → ℝ)
  have ha (t : ℝ) : 0 < a t := Real.exp_pos _
  have ht (t : ℝ) (x : M) :
      HasDerivAt (fun s => U s x) (a t * K * u x) t := by
    simpa only [U, a, id_eq, mul_one, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id t).const_mul K).exp.mul_const (u x))
  have hs (t : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (U t) :=
    contMDiff_const.mul u.contMDiff
  have hU (t : ℝ) (x : M) :
      laplacian (LeviCivita g) g (U t) x +
          g.inner x (X x) (gradientFun g (U t) x) ≤ a t * K * u x := by
    have hgrad := gradientFun_const_smul g (a t) (u.contMDiff.mdifferentiable (by simp) x)
    have hlap := laplacian_const_smul (LeviCivita g) g (a t)
      (fun z => u.contMDiff.mdifferentiable (by simp) z) ((gradG g u).mdifferentiable x)
    change laplacian (LeviCivita g) g (a t • (u : M → ℝ)) x +
      g.inner x (X x) (gradientFun g (a t • (u : M → ℝ)) x) ≤ _
    rw [hlap, hgrad, map_smul, smul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (hL x) (ha t).le]
  intro y
  by_contra hy
  have hypos : 0 < U 1 y := mul_pos (ha 1) (lt_of_le_of_ne (hu y) (Ne.symm hy))
  have h := scalar_strong_maximum_principle_fixed_metric_with_locally_bounded_drift_spatial
    (I := I) g (T := 1) zero_lt_one (fun _ x => X x) (fun s hsc => by
      obtain ⟨C, hc, hbound⟩ := hX s hsc
      exact ⟨C, hc, fun _ _ x hx => hbound x hx⟩)
    U (by
      have ha' : Continuous a := Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact ((ha'.comp continuous_fst).mul
        (u.contMDiff.continuous.comp continuous_snd)).continuousOn)
    (fun t _ x => mul_nonneg (ha t).le (hu x))
    (fun t _ _ x => (ht t x).differentiableAt.differentiableWithinAt)
    (fun t _ _ => hs t)
    (fun t hmem _ x => by
      have huI : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t :=
        uniqueDiffOn_Icc zero_lt_one t hmem
      rw [((ht t x).hasDerivWithinAt.derivWithin huI)]
      have hL' := hU t x
      rw [laplacian_levi_eq g (hs t) x] at hL'
      exact sub_nonneg.mpr hL') hypos p
  simp only [U, Pi.smul_apply, smul_eq_mul, hp, mul_zero, lt_self_iff_false] at h

/-- A local version for a nonnegative function, using the connected component of a
neighborhood on which both the inequality and a drift bound hold. -/
theorem strong_minimum_near [LocallyConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (X : (x : M) → TangentSpace I x) (K C : ℝ) (u : C^∞⟮I, M; ℝ⟯) (p : M)
    (hp : u p = 0) (hu : ∀ x, 0 ≤ u x)
    (hX : ∀ᶠ x in 𝓝 p, g.inner x (X x) (X x) ≤ C)
    (hL : ∀ᶠ x in 𝓝 p, laplacian (LeviCivita g) g u x +
      g.inner x (X x) (gradientFun g u x) ≤ K * u x) : ∀ᶠ y in 𝓝 p, u y = 0 := by
  obtain ⟨s, hsub, hs, hps⟩ := mem_nhds_iff.mp (hX.and hL)
  let V : TopologicalSpace.Opens M := ⟨connectedComponentIn s p, hs.connectedComponentIn⟩
  have hpV : p ∈ V := mem_connectedComponentIn hps
  have hVs (y : V) : (y : M) ∈ s := connectedComponentIn_subset s p y.property
  let _ : ConnectedSpace V := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponentIn_iff.mpr hps)
  let v : C^∞⟮I, V; ℝ⟯ :=
    ⟨fun y => u y.val, u.contMDiff.comp (contMDiff_subtype_val (I := I) (U := V))⟩
  let Z (y : V) : TangentSpace I y := X y.val
  have hB (y : V) : (g.restrictOpen V).inner y (Z y) (Z y) ≤ C := (hsub (hVs y)).1
  have hineq (y : V) : laplacian (LeviCivita (g.restrictOpen V)) (g.restrictOpen V) v y +
      (g.restrictOpen V).inner y (Z y) (gradientFun (g.restrictOpen V) v y) ≤ K * v y := by
    have hgrad := gradFun_restrictOpen g V u y (u.contMDiff.mdifferentiable (by simp) _)
    rw [mfderiv_subtype_val_apply] at hgrad
    change laplacian (LeviCivita (g.restrictOpen V)) (g.restrictOpen V) (fun z : V => u ↑z) y +
      g.inner (y : M) (X y.val) (gradFun (g.restrictOpen V) (fun z : V => u ↑z) y) ≤ K * u ↑y
    rw [laplacian_restrictOpen g V u u.contMDiff y, hgrad]
    exact (hsub (hVs y)).2
  have hall := strong_minimum (g.restrictOpen V) Z K v
    (fun _ _ => ⟨max C 0, le_max_right _ _, fun x _ => (hB x).trans (le_max_left _ _)⟩)
    (fun x => hu x.val) hineq ⟨p, hpV⟩ hp
  filter_upwards [V.isOpen.mem_nhds hpV] with y hy
  exact hall ⟨y, hy⟩

end BryantComparison
