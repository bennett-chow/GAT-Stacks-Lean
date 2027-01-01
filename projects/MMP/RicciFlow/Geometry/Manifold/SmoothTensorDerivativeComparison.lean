/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorCovariantDerivatives
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Recurrence
import Mathlib.Topology.Separation.Regular
import RicciFlow.Geometry.Manifold.TensorNormChartComparison

/-!
# Same-order comparison of tensor coordinate and covariant derivatives

On a compact part of a canonical chart, the intrinsic norms of actual iterated
Levi-Civita derivatives and ordinary coordinate derivative norms control one
another through the same order. Constants depend on the metric, chart, compact
set, and derivative order, and are chosen before the tensor field.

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

-- The derivative directions occupy the first slots; original tensor slots follow.
private def derivativeSlots {r j : ℕ} (a : Fin (r + j) → Idx) : Fin j → Idx :=
  fun i => a ⟨i.val, by omega⟩

private def tensorSlots {r j : ℕ} (a : Fin (r + j) → Idx) : Fin r → Idx :=
  fun i => a ⟨j + i.val, by omega⟩

private def joinSlots {r j : ℕ} (b : Fin j → Idx) (a : Fin r → Idx) :
    Fin (r + j) → Idx :=
  fun i => if hi : i.val < j then b ⟨i.val, hi⟩ else a ⟨i.val - j, by omega⟩

omit [Fintype Idx] in
private theorem derivativeSlots_join {r j : ℕ} (b : Fin j → Idx) (a : Fin r → Idx) :
    derivativeSlots (joinSlots b a) = b := by
  funext i
  simp [derivativeSlots, joinSlots, i.isLt]

omit [Fintype Idx] in
private theorem tensorSlots_join {r j : ℕ} (b : Fin j → Idx) (a : Fin r → Idx) :
    tensorSlots (joinSlots b a) = a := by
  funext i
  simp [tensorSlots, joinSlots]

omit [FiniteDimensional ℝ E] in
private theorem flat_components_eq {s : Set E} (hs : IsOpen s) (v : Idx → E)
    {r : ℕ} {F : E → (Fin r → Idx) → ℝ}
    (hF : ∀ a, ContDiffOn ℝ ∞ (fun y => F y a) s) (j : ℕ) :
    ∀ x ∈ s, ∀ a : Fin (r + j) → Idx,
      iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v) (fun _ _ _ _ => 0) F j x a =
      iteratedFDeriv ℝ j (fun y => F y (tensorSlots a)) x
        (fun i => v (derivativeSlots a i)) := by
  classical
  induction j with
  | zero =>
    intro x _ a
    have ha : tensorSlots a = a := by
      funext i
      simp [tensorSlots]
    simp only [iterCovComp_zero, ha, iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro x hx a
    have htail : tensorSlots (Fin.tail a) = tensorSlots a := by
      funext i
      dsimp [tensorSlots, Fin.tail]
      congr 1
      apply Fin.ext
      dsimp
      omega
    have hderiv : (fun i => v (derivativeSlots (Fin.tail a) i)) =
        Fin.tail (fun i => v (derivativeSlots a i)) := by rfl
    have hev : (fun y => iterCovComp (I := 𝓘(ℝ, E)) (constantFrame v)
        (fun _ _ _ _ => 0) F j y (Fin.tail a)) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ j (fun z => F z (tensorSlots a)) y
          (Fin.tail (fun i => v (derivativeSlots a i)))) := by
      filter_upwards [hs.mem_nhds hx] with y hy
      rw [ih y hy, htail, hderiv]
    rw [iterCovComp_succ]
    simp only [covDerivStepComp, frameDirectionalDerivatives,
      DifferentialGeometry.mvfderiv_real_eq_mfderiv, mfderiv_eq_fderiv,
      zero_mul, Finset.sum_const_zero, sub_zero]
    rw [hev.fderiv_eq]
    exact (((hF (tensorSlots a)).contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := j) (by exact_mod_cast (ENat.natCast_lt_top j))).iteratedFDeriv_succ_apply_left'.symm

private theorem flat_norm_equivalence (b : Module.Basis Idx ℝ E) (r j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : (Fin r → Idx) → E [×j]→L[ℝ] ℝ,
      ‖T‖ ≤ C * compL2 (fun a : Fin (r + j) → Idx =>
        T (tensorSlots a) (fun i => b (derivativeSlots a i))) ∧
      compL2 (fun a : Fin (r + j) → Idx =>
        T (tensorSlots a) (fun i => b (derivativeSlots a i))) ≤ C * ‖T‖ := by
  classical
  let L : ((Fin r → Idx) → E [×j]→L[ℝ] ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (r + j) → Idx) := {
    toFun T := WithLp.toLp 2 (fun a => T (tensorSlots a)
      (fun i => b (derivativeSlots a i)))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hL : Function.Injective L := by
    intro T U h
    funext a
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin j => b)
    intro slots
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin (r + j) → Idx) =>
      v (joinSlots slots a)) h
    change T (tensorSlots (joinSlots slots a))
      (fun i => b (derivativeSlots (joinSlots slots a) i)) =
      U (tensorSlots (joinSlots slots a))
        (fun i => b (derivativeSlots (joinSlots slots a) i)) at he
    rw [tensorSlots_join, derivativeSlots_join] at he
    exact he
  let : FiniteDimensional ℝ ((Fin r → Idx) → E [×j]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective L hL
  have heq (T : (Fin r → Idx) → E [×j]→L[ℝ] ℝ) : ‖L T‖ =
      compL2 (fun a : Fin (r + j) → Idx =>
        T (tensorSlots a) (fun i => b (derivativeSlots a i))) := by
    rw [EuclideanSpace.norm_eq]
    simp only [compL2, compL2Sq, Real.norm_eq_abs, sq_abs]
    rfl
  obtain ⟨K, hK, hanti⟩ := L.injective_iff_antilipschitz.mp hL
  let C : ℝ := K + ‖L.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun T => ⟨?_, ?_⟩⟩
  · have h := ZeroHomClass.bound_of_antilipschitz L hanti T
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [norm_nonneg L.toContinuousLinearMap])
      (compL2_nonneg _))
  · rw [← heq]
    exact (L.toContinuousLinearMap.le_opNorm T).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [K.coe_nonneg]) (norm_nonneg T))

open DifferentialGeometry.Geometry.Operator
open SmoothTensorCovariantDerivatives

section Manifold
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem actual_components_eq (g : SmoothRiemannianMetric I M) (p : M)
    (A : Tensor0SField ∞ 2 (I := I) (M := M)) (r : ℕ) :
    ∀ y ∈ (extChartAt I p).target, ∀ a : Fin (2 + r) → CoordinateIdx (𝕜 := ℝ) E,
      iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
        (fun y i j k => chartChristoffel g p i j k y)
        (fun y a => chartComponent g p 0 A y a) r y a =
        chartComponent g p r A y a := by
  classical
  induction r with
  | zero => intro y _ a; rfl
  | succ r ih =>
    intro y hy a
    have hev : (fun z => iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
        (fun y i j k => chartChristoffel g p i j k y)
        (fun y a => chartComponent g p 0 A y a) r z
          (Fin.tail a)) =ᶠ[𝓝 y] (fun z => chartComponent g p r A z (Fin.tail a)) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hy)
        (fun z hz => ih z hz (Fin.tail a))
    rw [iterCovComp_succ, chartComponent_succ g p r A hy a]
    simp only [covDerivStepComp, frameDirectionalDerivatives,
      DifferentialGeometry.mvfderiv_real_eq_mfderiv, mfderiv_eq_fderiv]
    rw [hev.fderiv_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ih y hy]


private theorem component_comparison (g : SmoothRiemannianMetric I M) (p : M)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ A : Tensor0SField ∞ 2 (I := I) (M := M), ∀ y ∈ K,
      (compL2 (chartComponent g p m A y) ≤ C * ∑ j ∈ Finset.range (m + 1),
        compL2 (fun a : Fin (2 + j) → CoordinateIdx (𝕜 := ℝ) E =>
          iteratedFDeriv ℝ j (fun z => chartComponent g p 0 A z (tensorSlots a)) y
            (fun i => chartModelBasis E (derivativeSlots a i)))) ∧
      (compL2 (fun a : Fin (2 + m) → CoordinateIdx (𝕜 := ℝ) E =>
          iteratedFDeriv ℝ m (fun z => chartComponent g p 0 A z (tensorSlots a)) y
            (fun i => chartModelBasis E (derivativeSlots a i))) ≤ D * ∑ j ∈ Finset.range (m + 1),
        compL2 (chartComponent g p j A y)) := by
  have hΓ (i j k) : ContDiffOn ℝ ∞ (fun y => chartChristoffel g p i j k y)
      (extChartAt I p).target := by
    simpa only [(isOpen_extChartAt_target (I := I) p).interior_eq] using
      chartChristoffel_contDiffOn_interior (I := I) g p i j k
  obtain ⟨C, hC, hc⟩ := connection_bound (isOpen_extChartAt_target p) hK hKs
    (chartModelBasis E) (fun y i j k => chartChristoffel g p i j k y)
    (fun _ _ _ _ => 0) hΓ (fun _ _ _ => contDiffOn_const) 2 m
  obtain ⟨D, hD, hd⟩ := connection_bound (isOpen_extChartAt_target p) hK hKs
    (chartModelBasis E) (fun _ _ _ _ => 0)
    (fun y i j k => chartChristoffel g p i j k y)
    (fun _ _ _ => contDiffOn_const) hΓ 2 m
  refine ⟨C, D, hC, hD, fun A y hy => ?_⟩
  have he (j : ℕ) : iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
      (fun y i j k => chartChristoffel g p i j k y)
      (fun y a => chartComponent g p 0 A y a) j y =
      chartComponent g p j A y := funext (actual_components_eq g p A j y (hKs hy))
  have hflat (j : ℕ) : iterCovComp (I := 𝓘(ℝ, E)) (constantFrame (chartModelBasis E))
      (fun _ _ _ _ => 0)
      (fun y a => chartComponent g p 0 A y a) j y =
      (fun a => iteratedFDeriv ℝ j (fun z => chartComponent g p 0 A z (tensorSlots a)) y
        (fun i => chartModelBasis E (derivativeSlots a i))) :=
    funext (flat_components_eq (isOpen_extChartAt_target p) (chartModelBasis E)
      (fun a => contDiffOn_chartComponent g p 0 A Subset.rfl a) j y (hKs hy))
  constructor
  · simpa only [he, hflat] using hc
      (fun y a => chartComponent g p 0 A y a)
      (fun a => contDiffOn_chartComponent g p 0 A Subset.rfl a) y hy
  · simpa only [he, hflat] using hd
      (fun y a => chartComponent g p 0 A y a)
      (fun a => contDiffOn_chartComponent g p 0 A Subset.rfl a) y hy

namespace SmoothTensorCovariantDerivatives

/-- Uniform two-sided, same-order estimates on a compact canonical chart restriction.
The common positive constant is independent of both the tensor field and the point.
The statement includes order zero, empty compact sets, and zero-dimensional models. -/
theorem exists_covariant_chart_derivative_bounds
    (g : SmoothRiemannianMetric I M) (p : M)
    {K : Set E} (hK : IsCompact K) (hKs : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Tensor0SField ∞ 2 (I := I) (M := M), ∀ y ∈ K,
      (tensor0SFiberNorm g ((extChartAt I p).symm y) (2 + m)
        (iterCov g 2 A m
          ((extChartAt I p).symm y)) ≤ C * ∑ j ∈ Finset.range (m + 1),
            ‖fun a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E =>
              iteratedFDerivWithin ℝ j (fun z => chartComponent g p 0 A z a)
                (extChartAt I p).target y‖) ∧
      (‖fun a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E =>
        iteratedFDerivWithin ℝ m (fun z => chartComponent g p 0 A z a)
          (extChartAt I p).target y‖ ≤ C * ∑ j ∈ Finset.range (m + 1),
        tensor0SFiberNorm g ((extChartAt I p).symm y) (2 + j)
          (iterCov g 2 A j
            ((extChartAt I p).symm y))) := by
  classical
  obtain ⟨C, D, hC, hD, hcomp⟩ := component_comparison g p hK hKs m
  choose B hB hbn using fun j : ℕ =>
    flat_norm_equivalence (chartModelBasis E) 2 j
  choose L hL han using fun j : ℕ =>
    exists_tensor0SFiberNorm_compL2_equivalence_on_chart_compact g p (2 + j) hK hKs
  let Bs := 1 + ∑ j ∈ Finset.range (m + 1), B j
  let As := 1 + ∑ j ∈ Finset.range (m + 1), L j
  have hBs : 0 < Bs := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hB j).le)
  have hAs : 0 < As := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hL j).le)
  have hb (j : ℕ) (hj : j ∈ Finset.range (m + 1)) : B j ≤ Bs := by
    have := Finset.single_le_sum (fun k _ => (hB k).le) hj
    dsimp [Bs]; linarith
  have ha (j : ℕ) (hj : j ∈ Finset.range (m + 1)) : L j ≤ As := by
    have := Finset.single_le_sum (fun k _ => (hL k).le) hj
    dsimp [As]; linarith
  let C₁ := L m * C * Bs
  let C₂ := B m * D * As
  refine ⟨max C₁ C₂, (lt_of_lt_of_le (mul_pos (mul_pos (hL m) hC) hBs) (le_max_left _ _)), ?_⟩
  intro A y hy
  let N (j : ℕ) := tensor0SFiberNorm g ((extChartAt I p).symm y) (2 + j)
    (iterCov g 2 A j ((extChartAt I p).symm y))
  let F (j : ℕ) := fun a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E =>
    iteratedFDeriv ℝ j (fun z => chartComponent g p 0 A z a) y
  let Q (j : ℕ) := compL2 (fun a : Fin (2 + j) → CoordinateIdx (𝕜 := ℝ) E =>
    F j (tensorSlots a) (fun i => chartModelBasis E (derivativeSlots a i)))
  have hN (j : ℕ) : 0 ≤ N j := Real.sqrt_nonneg _
  have hactual (j : ℕ) : N j ≤ L j * compL2 (chartComponent g p j A y) ∧
      compL2 (chartComponent g p j A y) ≤ L j * N j :=
    han j y hy (iterCov g 2 A j _)
  have hflat (j : ℕ) : ‖F j‖ ≤ B j * Q j ∧ Q j ≤ B j * ‖F j‖ := hbn j (F j)
  have hfwd : N m ≤ C₁ * ∑ j ∈ Finset.range (m + 1), ‖F j‖ := by
    calc
      N m ≤ L m * compL2 (chartComponent g p m A y) := (hactual m).1
      _ ≤ L m * (C * ∑ j ∈ Finset.range (m + 1), Q j) :=
        mul_le_mul_of_nonneg_left (by
          have h := (hcomp A y hy).1
          exact h)
          (hL m).le
      _ ≤ L m * (C * ∑ j ∈ Finset.range (m + 1), Bs * ‖F j‖) := by
        apply mul_le_mul_of_nonneg_left _ (hL m).le
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Finset.sum_le_sum fun j hj => (hflat j).2.trans
          (mul_le_mul_of_nonneg_right (hb j hj) (norm_nonneg _))
      _ = C₁ * ∑ j ∈ Finset.range (m + 1), ‖F j‖ := by
        rw [← Finset.mul_sum]; dsimp [C₁]; ring
  have hrev : ‖F m‖ ≤ C₂ * ∑ j ∈ Finset.range (m + 1), N j := by
    calc
      ‖F m‖ ≤ B m * Q m := (hflat m).1
      _ ≤ B m * (D * ∑ j ∈ Finset.range (m + 1), compL2 (chartComponent g p j A y)) :=
        mul_le_mul_of_nonneg_left (by
          have h := (hcomp A y hy).2
          exact h)
          (hB m).le
      _ ≤ B m * (D * ∑ j ∈ Finset.range (m + 1), As * N j) := by
        apply mul_le_mul_of_nonneg_left _ (hB m).le
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact Finset.sum_le_sum fun j hj => (hactual j).2.trans
          (mul_le_mul_of_nonneg_right (ha j hj) (hN j))
      _ = C₂ * ∑ j ∈ Finset.range (m + 1), N j := by
        rw [← Finset.mul_sum]; dsimp [C₂]; ring
  have hwithin (j : ℕ) : (fun a : Fin 2 → CoordinateIdx (𝕜 := ℝ) E =>
      iteratedFDerivWithin ℝ j (fun z => chartComponent g p 0 A z a)
        (extChartAt I p).target y) = F j := by
    funext a
    exact iteratedFDerivWithin_of_isOpen j (isOpen_extChartAt_target p) (hKs hy)
  simp only [hwithin]
  exact ⟨hfwd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Finset.sum_nonneg fun j _ => norm_nonneg _)),
    hrev.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Finset.sum_nonneg fun j _ => hN j))⟩

end SmoothTensorCovariantDerivatives
end Manifold
