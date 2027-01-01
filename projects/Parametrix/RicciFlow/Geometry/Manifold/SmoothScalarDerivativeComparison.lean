/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothScalarCovariantDerivatives
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Recurrence
import Mathlib.Topology.Separation.Regular
import RicciFlow.Geometry.Manifold.TensorNormChartComparison

/-!
# Same-order comparison of scalar coordinate and covariant derivatives

On a compact part of a canonical chart, the intrinsic norms of actual iterated
Levi-Civita derivatives and ordinary coordinate derivative norms control one
another through the same order. Constants depend on the metric, chart, compact
set, and derivative order, and are chosen before the scalar function.

The shared connection-comparison recurrence is applied in both directions to the
Levi-Civita Christoffel symbols and the zero connection. Its coefficient bounds
are taken on one precompact neighborhood. The two realization lemmas identify
these recurrences with genuine covariant and ordinary derivatives.
-/

noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates

variable {E Idx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype Idx]

private def constantFrame (v : Idx → E) : Idx → (x : E) → TangentSpace 𝓘(ℝ, E) x :=
  fun i _ => v i

omit [FiniteDimensional ℝ E] [Fintype Idx] in
private theorem frame_smooth (v : Idx → E) (s : Set E) (i : Idx) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) y (v i)) s := by
  intro x hx
  exact contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mpr contDiffWithinAt_const

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuousOn_compL2 {s : Set E} {r : ℕ}
    {A : E → (Fin r → Idx) → ℝ} (h : ∀ i, ContinuousOn (fun x => A x i) s) :
    ContinuousOn (fun x => compL2 (A x)) s := by
  classical
  exact (continuousOn_finsetSum Finset.univ (fun i _ => (h i).pow 2)).sqrt

private theorem connection_bound {s K : Set E} (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (v : Idx → E) (Γ₁ Γ₂ : E → Idx → Idx → Idx → ℝ)
    (h₁ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => Γ₁ x i j k) s)
    (h₂ : ∀ i j k, ContDiffOn ℝ ∞ (fun x => Γ₂ x i j k) s)
    (r m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : E → (Fin r → Idx) → ℝ,
      (∀ a, ContDiffOn ℝ ∞ (fun x => F x a) s) → ∀ x ∈ K,
      compL2 (iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) Γ₁ F m x) ≤
        C * ∑ j ∈ Finset.range (m + 1),
          compL2 (iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) Γ₂ F j x) := by
  classical
  obtain ⟨u, hu, hKu, hus, huc⟩ := exists_open_between_and_isCompact_closure hK hs hKs
  have hus' : u ⊆ s := subset_closure.trans hus
  have hcoef (c : ℕ) : ContinuousOn (fun x =>
      compL2 (iterCovCompU (I := 𝓘(ℝ, E)) (constantFrame v) Γ₂
        (christoffelDifferenceField Γ₁ Γ₂) c x)) s := by
    apply continuousOn_compL2
    intro a
    exact (iterCovCompU_contMDiffOn hs _ Γ₂ _ (frame_smooth v s)
      (fun i j k => (h₂ i j k).contMDiffOn)
      (fun a => ((h₁ (a 0) (a 1) (a 2)).sub
        (h₂ (a 0) (a 1) (a 2))).contMDiffOn) c a).continuousOn
  have hbound (c : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ u,
      compL2 (iterCovCompU (I := 𝓘(ℝ, E)) (constantFrame v) Γ₂
        (christoffelDifferenceField Γ₁ Γ₂) c x) ≤ B := by
    obtain ⟨B, hB⟩ := huc.exists_bound_of_continuousOn ((hcoef c).mono hus)
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    exact (le_abs_self _).trans ((hB x (subset_closure hx)).trans (le_max_left _ _))
  choose B hB hbound using hbound
  let C := iteratedRecurrenceConstant B m r
  have hC : 0 ≤ C := iterated_recurrence_constant_nonneg hB m r
  refine ⟨1 + C, by positivity, ?_⟩
  intro F hF x hx
  let S := ∑ j ∈ Finset.range (m + 1),
    compL2 (iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) Γ₂ F j x)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => compL2_nonneg _
  have hm : compL2 (iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) Γ₂ F m x) ≤ S :=
    Finset.single_le_sum (f := fun j => compL2
      (iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) Γ₂ F j x))
      (fun j _ => compL2_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hsum : (∑ j ∈ Finset.range m,
      compL2 (iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) Γ₂ F j x)) ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
      (fun j _ _ => compL2_nonneg _)
  by_cases hm0 : m = 0
  · subst m
    exact hm.trans (show S ≤ (1 + C) * S by nlinarith)
  · have h := connection_comparison_component_bound_at_zero hu (constantFrame v) Γ₁ Γ₂
      (frame_smooth v u) (fun i j k => ((h₁ i j k).mono hus').contMDiffOn)
      (fun i j k => ((h₂ i j k).mono hus').contMDiffOn) F
      (fun a => ((hF a).mono hus').contMDiffOn) B hB 1 zero_le_one le_rfl
      (by simpa only [mul_one] using hbound) (hKu hx) m m (Nat.pos_of_ne_zero hm0) le_rfl
    dsimp [C] at hC
    dsimp [S] at hm hsum hS
    simpa only [one_mul] using h.trans (by dsimp [C, S]; nlinarith)

omit [FiniteDimensional ℝ E] in
private theorem flat_components_eq {s : Set E} (hs : IsOpen s) (v : Idx → E)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (r : ℕ) :
    ∀ x ∈ s, ∀ a : Fin (0 + r) → Idx,
      iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) (fun _ _ _ _ => 0)
        (fun y (_ : Fin 0 → Idx) => f y) r x a =
      iteratedFDeriv ℝ (0 + r) f x (fun i => v (a i)) := by
  classical
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro x hx a
    have hev : (fun y => iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v)
        (fun _ _ _ _ => 0) (fun y (_ : Fin 0 → Idx) => f y) r y (Fin.tail a)) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ (0 + r) f y (fun i => v (Fin.tail a i))) :=
      Filter.eventually_of_mem (hs.mem_nhds hx) (fun y hy => ih y hy (Fin.tail a))
    rw [iterCovComp_succ]
    simp only [covDerivStepComp, frameDirectionalDerivatives,
      DifferentialGeometry.mvfderiv_real_eq_mfderiv, mfderiv_eq_fderiv,
      zero_mul, Finset.sum_const_zero, sub_zero]
    rw [hev.fderiv_eq]
    change fderiv ℝ (fun y => iteratedFDeriv ℝ (0 + r) f y
      (fun i => v (Fin.tail a i))) x (v (a 0)) = _
    exact (((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv (m := 0 + r)
      (by exact_mod_cast (ENat.natCast_lt_top (0 + r)))).iteratedFDeriv_succ_apply_left'
      (m := fun i => v (a i))).symm

open DifferentialGeometry.Geometry.Operator
open SmoothScalarCovariantDerivatives

section Manifold
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem actual_components_eq (g : SmoothRiemannianMetric I M) (p : M)
    (f : C^∞⟮I, M; ℝ⟯) (r : ℕ) :
    ∀ y ∈ (extChartAt I p).target, ∀ a : Fin (0 + r) → CoordinateIdx (𝕜 := ℝ) E,
      iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
        (fun y i j k => chartChristoffel g p i j k y)
        (fun y (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm y)) r y a =
        chartComponent g p r f y a := by
  classical
  induction r with
  | zero => intro y _ a; exact (chartComponent_zero g p f y a).symm
  | succ r ih =>
    intro y hy a
    have hev : (fun z => iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
        (fun y i j k => chartChristoffel g p i j k y)
        (fun y (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm y)) r z
          (Fin.tail a)) =ᶠ[𝓝 y] (fun z => chartComponent g p r f z (Fin.tail a)) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hy)
        (fun z hz => ih z hz (Fin.tail a))
    rw [iterCovComp_succ, chartComponent_succ g p r f hy a]
    simp only [covDerivStepComp, frameDirectionalDerivatives,
      DifferentialGeometry.mvfderiv_real_eq_mfderiv, mfderiv_eq_fderiv]
    rw [hev.fderiv_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ih y hy]

omit [I.Boundaryless] in
private theorem scalar_chart_smooth (g : SmoothRiemannianMetric I M) (p : M)
    (f : C^∞⟮I, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (fun y => f ((extChartAt I p).symm y)) (extChartAt I p).target := by
  simpa only [chartComponent_zero] using
    contDiffOn_chartComponent g p 0 f (W := (extChartAt I p).target) Subset.rfl
      (fun j => Fin.elim0 j)

private theorem component_comparison (g : SmoothRiemannianMetric I M) (p : M)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : C^∞⟮I, M; ℝ⟯, ∀ y ∈ K,
      (compL2 (chartComponent g p m f y) ≤ C * ∑ j ∈ Finset.range (m + 1),
        compL2 (fun a : Fin (0 + j) → CoordinateIdx (𝕜 := ℝ) E =>
          iteratedFDeriv ℝ (0 + j) (fun z => f ((extChartAt I p).symm z)) y
            (fun i => chartModelBasis E (a i)))) ∧
      (compL2 (fun a : Fin (0 + m) → CoordinateIdx (𝕜 := ℝ) E =>
          iteratedFDeriv ℝ (0 + m) (fun z => f ((extChartAt I p).symm z)) y
            (fun i => chartModelBasis E (a i))) ≤ D * ∑ j ∈ Finset.range (m + 1),
        compL2 (chartComponent g p j f y)) := by
  have hΓ (i j k) : ContDiffOn ℝ ∞ (fun y => chartChristoffel g p i j k y)
      (extChartAt I p).target := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) g p i j k
  obtain ⟨C, hC, hc⟩ := connection_bound (isOpen_extChartAt_target p) hK hKs
    (chartModelBasis E) (fun y i j k => chartChristoffel g p i j k y)
    (fun _ _ _ _ => 0) hΓ (fun _ _ _ => contDiffOn_const) 0 m
  obtain ⟨D, hD, hd⟩ := connection_bound (isOpen_extChartAt_target p) hK hKs
    (chartModelBasis E) (fun _ _ _ _ => 0)
    (fun y i j k => chartChristoffel g p i j k y)
    (fun _ _ _ => contDiffOn_const) hΓ 0 m
  refine ⟨C, D, hC, hD, fun f y hy => ?_⟩
  have he (j : ℕ) : iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
      (fun y i j k => chartChristoffel g p i j k y)
      (fun y (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm y)) j y =
      chartComponent g p j f y := funext (actual_components_eq g p f j y (hKs hy))
  have hflat (j : ℕ) : iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
      (fun _ _ _ _ => 0)
      (fun y (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm y)) j y =
      (fun a => iteratedFDeriv ℝ (0 + j) (fun z => f ((extChartAt I p).symm z)) y
        (fun i => chartModelBasis E (a i))) :=
    funext (flat_components_eq (isOpen_extChartAt_target p) (chartModelBasis E)
      (scalar_chart_smooth g p f) j y (hKs hy))
  constructor
  · simpa only [he, hflat] using hc
      (fun y (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm y))
      (fun _ => scalar_chart_smooth g p f) y hy
  · simpa only [he, hflat] using hd
      (fun y (_ : Fin 0 → CoordinateIdx (𝕜 := ℝ) E) => f ((extChartAt I p).symm y))
      (fun _ => scalar_chart_smooth g p f) y hy

namespace SmoothScalarCovariantDerivatives

/-- Uniform two-sided, same-order estimates on a compact canonical chart restriction.
The common positive constant is independent of both the function and the point.
The statement includes order zero, empty compact sets, and zero-dimensional models. -/
theorem exists_covariant_chart_derivative_bounds
    (g : SmoothRiemannianMetric I M) (p : M)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : C^∞⟮I, M; ℝ⟯, ∀ y ∈ K,
      (tensor0SFiberNorm g ((extChartAt I p).symm y) (0 + m)
        (iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) m
          ((extChartAt I p).symm y)) ≤ C * ∑ j ∈ Finset.range (m + 1),
            ‖iteratedFDerivWithin ℝ j (fun z => f ((extChartAt I p).symm z))
              (extChartAt I p).target y‖) ∧
      (‖iteratedFDerivWithin ℝ m (fun z => f ((extChartAt I p).symm z))
          (extChartAt I p).target y‖ ≤ C * ∑ j ∈ Finset.range (m + 1),
        tensor0SFiberNorm g ((extChartAt I p).symm y) (0 + j)
          (iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) j
            ((extChartAt I p).symm y))) := by
  classical
  obtain ⟨C, D, hC, hD, hcomp⟩ := component_comparison g p hK hKs m
  choose B hB hbn using fun j : ℕ =>
    ContinuousMultilinearMap.exists_compL2_basis_norm_equivalence (chartModelBasis E) (0 + j)
  choose A hA han using fun j : ℕ =>
    exists_tensor0SFiberNorm_compL2_equivalence_on_chart_compact g p (0 + j) hK hKs
  let Bs := 1 + ∑ j ∈ Finset.range (m + 1), B j
  let As := 1 + ∑ j ∈ Finset.range (m + 1), A j
  have hBs : 0 < Bs := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hB j).le)
  have hAs : 0 < As := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hA j).le)
  have hb (j : ℕ) (hj : j ∈ Finset.range (m + 1)) : B j ≤ Bs := by
    have := Finset.single_le_sum (fun k _ => (hB k).le) hj
    dsimp [Bs]; linarith
  have ha (j : ℕ) (hj : j ∈ Finset.range (m + 1)) : A j ≤ As := by
    have := Finset.single_le_sum (fun k _ => (hA k).le) hj
    dsimp [As]; linarith
  let C₁ := A m * C * Bs
  let C₂ := B m * D * As
  refine ⟨max C₁ C₂, (lt_of_lt_of_le (mul_pos (mul_pos (hA m) hC) hBs) (le_max_left _ _)), ?_⟩
  intro f y hy
  let N (j : ℕ) := tensor0SFiberNorm g ((extChartAt I p).symm y) (0 + j)
    (iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) j ((extChartAt I p).symm y))
  let F (j : ℕ) := iteratedFDeriv ℝ j (fun z => f ((extChartAt I p).symm z)) y
  let Q (j : ℕ) := compL2 (fun a : Fin j → CoordinateIdx (𝕜 := ℝ) E =>
    F j (fun i => chartModelBasis E (a i)))
  have hN (j : ℕ) : 0 ≤ N j := Real.sqrt_nonneg _
  have hactual (j : ℕ) : N j ≤ A j * compL2 (chartComponent g p j f y) ∧
      compL2 (chartComponent g p j f y) ≤ A j * N j :=
    han j y hy (iterCov g 0 (Tensor0SField.fromScalarField ∞ f f.contMDiff) j _)
  have hflat (j : ℕ) : ‖F j‖ ≤ B j * Q j ∧ Q j ≤ B j * ‖F j‖ := by
    have h := hbn j
    rw [Nat.zero_add] at h
    exact h (F j)
  have hQ (j : ℕ) : compL2 (fun a : Fin (0 + j) → CoordinateIdx (𝕜 := ℝ) E =>
      iteratedFDeriv ℝ (0 + j) (fun z => f ((extChartAt I p).symm z)) y
        (fun i => chartModelBasis E (a i))) = Q j := by
    dsimp [Q, F]
    rw [Nat.zero_add]
  have hfwd : N m ≤ C₁ * ∑ j ∈ Finset.range (m + 1), ‖F j‖ := by
    calc
      N m ≤ A m * compL2 (chartComponent g p m f y) := (hactual m).1
      _ ≤ A m * (C * ∑ j ∈ Finset.range (m + 1), Q j) :=
        mul_le_mul_of_nonneg_left (by
          have h := (hcomp f y hy).1
          simpa only [hQ] using h)
          (hA m).le
      _ ≤ A m * (C * ∑ j ∈ Finset.range (m + 1), Bs * ‖F j‖) := by
        apply mul_le_mul_of_nonneg_left _ (hA m).le
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Finset.sum_le_sum fun j hj => (hflat j).2.trans
          (mul_le_mul_of_nonneg_right (hb j hj) (norm_nonneg _))
      _ = C₁ * ∑ j ∈ Finset.range (m + 1), ‖F j‖ := by
        rw [← Finset.mul_sum]; dsimp [C₁]; ring
  have hrev : ‖F m‖ ≤ C₂ * ∑ j ∈ Finset.range (m + 1), N j := by
    calc
      ‖F m‖ ≤ B m * Q m := (hflat m).1
      _ ≤ B m * (D * ∑ j ∈ Finset.range (m + 1), compL2 (chartComponent g p j f y)) :=
        mul_le_mul_of_nonneg_left (by
          have h := (hcomp f y hy).2
          simpa only [hQ] using h)
          (hB m).le
      _ ≤ B m * (D * ∑ j ∈ Finset.range (m + 1), As * N j) := by
        apply mul_le_mul_of_nonneg_left _ (hB m).le
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact Finset.sum_le_sum fun j hj => (hactual j).2.trans
          (mul_le_mul_of_nonneg_right (ha j hj) (hN j))
      _ = C₂ * ∑ j ∈ Finset.range (m + 1), N j := by
        rw [← Finset.mul_sum]; dsimp [C₂]; ring
  have hwithin (j : ℕ) : iteratedFDerivWithin ℝ j
      (fun z => f ((extChartAt I p).symm z)) (extChartAt I p).target y = F j := by
    simpa only [F, Nat.zero_add] using
      iteratedFDerivWithin_of_isOpen j (isOpen_extChartAt_target p) (hKs hy)
  simp only [hwithin]
  exact ⟨hfwd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.sum_nonneg fun j _ => norm_nonneg _)),
    hrev.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun j _ => hN j))⟩

end SmoothScalarCovariantDerivatives
end Manifold
