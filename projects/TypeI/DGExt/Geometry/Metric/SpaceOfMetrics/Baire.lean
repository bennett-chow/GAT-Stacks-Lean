/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import DGExt.Geometry.Metric.SpaceOfMetrics.Basic

/-!
# Completeness and Baire property for `SymmTensor02Field I M` and `Met^∞(M)`

On a compact boundaryless smooth Hausdorff manifold `M` modelled on a finite-dimensional real normed
space `E`, this file proves:
- Completeness of `SymmTensor02Field I M` under the canonical translation-invariant uniformity
  `IsTopologicalAddGroup.rightUniformSpace` (`completeSpace_symmTensor02Field`), making
  `SymmTensor02Field I M` a Fréchet space (`IsCompletelyPseudoMetrizableSpace` and `T2Space`).
- `BaireSpace (SymmTensor02Field I M)`, `BaireSpace (Met I M)`, and `BaireSpace U` for every open
  subset `U` of `Met I M` or `SymmTensor02Field I M`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff _root_.Topology BigOperators Uniformity
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.SpaceOfMetrics

section Completeness

private lemma completeSpace_continuousMultilinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    ∀ k : ℕ, CompleteSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F)
  | 0 => by
      let e := continuousMultilinearCurryFin0 ℝ E F
      let hUE : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F ≃ᵤ F :=
        { toEquiv := e.toEquiv
          uniformContinuous_toFun := e.isometry.uniformContinuous
          uniformContinuous_invFun := e.symm.isometry.uniformContinuous }
      exact hUE.completeSpace_iff.mpr inferInstance
  | k + 1 => by
      have : CompleteSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) :=
        completeSpace_continuousMultilinearMap k
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
      let hUE : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) F ≃ᵤ
          (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) :=
        { toEquiv := e.toEquiv
          uniformContinuous_toFun := e.isometry.uniformContinuous
          uniformContinuous_invFun := e.symm.isometry.uniformContinuous }
      exact hUE.completeSpace_iff.mpr inferInstance

private lemma symmTensor02_cauchySeq_seminorms
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    (gRef : SmoothRiemannianMetric I M) {u : ℕ → SymmTensor02Field I M}
    (hu : @CauchySeq (SymmTensor02Field I M) ℕ
      (IsTopologicalAddGroup.rightUniformSpace (SymmTensor02Field I M)) _ u) :
    ∀ p : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      tensor02Seminorm gRef isCompact_univ p (u m - u n) < ε := by
  let : UniformSpace (SymmTensor02Field I M) :=
    IsTopologicalAddGroup.rightUniformSpace (SymmTensor02Field I M)
  have : IsUniformAddGroup (SymmTensor02Field I M) := isUniformAddGroup_of_addCommGroup
  rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff] at hu
  rw [(withSeminorms_tensor02CompactSeminormFamily (I := I) (M := M) gRef).tendsto_nhds _ 0] at hu
  intro p ε hε
  have hev := hu p ε hε
  simp only [Function.comp_apply, sub_zero, tensor02CompactSeminormFamily] at hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := hev
  exact ⟨max N₁ N₂, fun m hm n hn => hN (n, m) ⟨(le_max_left _ _).trans hn,
    (le_max_right _ _).trans hm⟩⟩

private lemma uniform_limit_iteratedFDeriv_smooth
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E → F} {U : Set E} (hU : IsOpen U)
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) U)
    (G : ∀ k : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F)
    (g : E → F)
    (hG : ∀ k : ℕ, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (f m)) (G k) atTop U)
    (hg0 : ∀ y ∈ U, G 0 y = (continuousMultilinearCurryFin0 ℝ E F).symm (g y)) :
    ContDiffOn ℝ ∞ g U ∧ ∀ k : ℕ, ∀ y ∈ U, iteratedFDeriv ℝ k g y = G k y := by
  have hcont : ∀ k : ℕ, ContinuousOn (G k) U := by
    intro k
    refine (hG k).continuousOn (Filter.Eventually.of_forall fun m => ?_).frequently
    have hm := (hf m).continuousOn_iteratedFDerivWithin (m := k) (mod_cast le_top) hU.uniqueDiffOn
    exact hm.congr fun y hy => (iteratedFDerivWithin_of_isOpen k hU hy).symm
  have hhas : ∀ k : ℕ, ∀ y ∈ U,
      HasFDerivAt (G k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F (G (k + 1) y)) y := by
    intro k y hy
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
    have hcur : TendstoUniformlyOn
        (fun m z => curry (iteratedFDeriv ℝ (k + 1) (f m) z))
        (fun z => curry (G (k + 1) z)) atTop U :=
      curry.isometry.uniformContinuous.comp_tendstoUniformlyOn (hG (k + 1))
    refine hasFDerivAt_of_tendstoUniformlyOn hU hcur (fun m z hz => ?_)
      (fun z hz => (hG k).tendsto_at hz) hy
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f m)) z :=
      ((hf m z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top k)
    change HasFDerivAt _
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F ∘
        iteratedFDeriv ℝ (k + 1) (f m)) z) z
    rw [← fderiv_iteratedFDeriv]
    exact hdiff.hasFDerivAt
  have hsmoothG : ∀ k j : ℕ, ContDiffOn ℝ k (G j) U := by
    intro k
    induction k with
    | zero => intro j; exact contDiffOn_zero.mpr (hcont j)
    | succ k ih =>
        intro j
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
        refine ⟨fun y hy => (hhas j y hy).differentiableAt.differentiableWithinAt,
          fun h => absurd h (by simp), ?_⟩
        let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F
        exact (curry.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
          (ih (j + 1))).congr fun y hy => (hhas j y hy).fderiv
  have hgsmooth : ContDiffOn ℝ ∞ g U := by
    rw [contDiffOn_infty]
    intro k
    let e0 := continuousMultilinearCurryFin0 ℝ E F
    refine (e0.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hsmoothG k 0)).congr fun y hy => ?_
    simp [hg0 y hy, e0]
  have heqG : ∀ k : ℕ, ∀ y ∈ U, iteratedFDeriv ℝ k g y = G k y := by
    intro k
    induction k with
    | zero =>
        intro y hy
        rw [hg0 y hy]
        ext v
        simp [iteratedFDeriv_zero_eq_comp]
    | succ k ih =>
        intro y hy
        have hev : iteratedFDeriv ℝ k g =ᶠ[𝓝 y] G k :=
          Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz => ih z hz
        have hfd : fderiv ℝ (iteratedFDeriv ℝ k g) y =
            continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
              (G (k + 1) y) := by
          rw [hev.fderiv_eq, (hhas k y hy).fderiv]
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd,
          LinearIsometryEquiv.symm_apply_apply]
  exact ⟨hgsmooth, heqG⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

/-- On a compact boundaryless Hausdorff smooth manifold modelled on a finite-dimensional real
normed space, the space `SymmTensor02Field I M` of smooth symmetric `(0,2)`-tensor fields is
sequentially and uniformly complete under `IsTopologicalAddGroup.rightUniformSpace`. -/
instance completeSpace_symmTensor02Field :
    @CompleteSpace (SymmTensor02Field I M)
      (IsTopologicalAddGroup.rightUniformSpace (SymmTensor02Field I M)) := by
  let : UniformSpace (SymmTensor02Field I M) :=
    IsTopologicalAddGroup.rightUniformSpace (SymmTensor02Field I M)
  have : IsUniformAddGroup (SymmTensor02Field I M) := isUniformAddGroup_of_addCommGroup
  have : (𝓤 (SymmTensor02Field I M)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  classical
  obtain ⟨gRef⟩ := exists_smoothRiemannianMetric (I := I) (M := M)
  have hcauchy := symmTensor02_cauchySeq_seminorms gRef hu
  let _ := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  have hw_cauchy : ∀ x : M, CauchySeq (fun n =>
      TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
        (fun q => (u n).toTensor0SField q) (extChartAt I x x)) := by
    intro x
    obtain ⟨C, hC0, hbound⟩ := chart_iteratedFDeriv_le_tensor02Seminorm gRef x isCompact_singleton
      (Set.singleton_subset_iff.mpr (mem_extChartAt_target x)) 0
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy 0 (ε / (C + 1)) (by positivity)
    refine ⟨N, fun n hn n₁ hn₁ => ?_⟩
    rw [dist_eq_norm]
    have hsub : TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
          (fun q => (u n).toTensor0SField q) -
        TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
          (fun q => (u n₁).toTensor0SField q) =
        TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
          (fun q => (u n - u n₁).toTensor0SField q) :=
      (tensor0SModelInChart_sub x (u n) (u n₁)).symm
    have hdiff : TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
            (fun q => (u n).toTensor0SField q) (extChartAt I x x) -
          TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
            (fun q => (u n₁).toTensor0SField q) (extChartAt I x x) =
        TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
          (fun q => (u n - u n₁).toTensor0SField q) (extChartAt I x x) := by
      rw [← Pi.sub_apply, hsub]
    have hmod : ‖TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
          (fun q => (u n - u n₁).toTensor0SField q) (extChartAt I x x)‖ ≤
        C * tensor02Seminorm gRef isCompact_univ 0 (u n - u n₁) := by
      have h0 := hbound (u n - u n₁) (extChartAt I x x) (Set.mem_singleton _) 0 (le_refl 0)
      rw [norm_iteratedFDeriv_zero] at h0
      refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC0)
      simp only [tensor02Seminorm_apply]
      exact tensor02SeminormFun_le_of_forall gRef _ 0 (u n - u n₁)
        (tensor02SeminormFun_nonneg gRef Set.univ 0 _)
        (fun a ha z _ => tensor02CovDerivNormWith_le_tensor02SeminormFun gRef isCompact_univ
          ha (Set.mem_univ z) _)
    calc ‖TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
              (fun q => (u n).toTensor0SField q) (extChartAt I x x) -
            TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
              (fun q => (u n₁).toTensor0SField q) (extChartAt I x x)‖
        = ‖TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
            (fun q => (u n - u n₁).toTensor0SField q) (extChartAt I x x)‖ := by rw [hdiff]
      _ ≤ C * tensor02Seminorm gRef isCompact_univ 0 (u n - u n₁) := hmod
      _ ≤ (C + 1) * tensor02Seminorm gRef isCompact_univ 0 (u n - u n₁) := by
            nlinarith [apply_nonneg (tensor02Seminorm gRef isCompact_univ 0) (u n - u n₁)]
      _ < (C + 1) * (ε / (C + 1)) := by
            gcongr
            exact hN n hn n₁ hn₁
      _ = ε := by field_simp
  choose w₀ hw₀ using fun x : M => cauchySeq_tendsto_of_complete (hw_cauchy x)
  let A₀_val : (x : M) → Tensor0SSpace 2 I x := fun x =>
    (trivializationAt (Tensor0SModel 2 ℝ E) (fun q => Tensor0SSpace 2 I q) x).symmL ℝ x (w₀ x)
  have hA₀_val : ∀ x : M, Tendsto (fun n => (u n).toTensor0SField x) atTop (𝓝 (A₀_val x)) := by
    intro x
    let e2 := trivializationAt (Tensor0SModel 2 ℝ E) (fun q => Tensor0SSpace 2 I q) x
    have hx_base : x ∈ e2.baseSet :=
      mem_baseSet_trivializationAt (Tensor0SModel 2 ℝ E) (fun q => Tensor0SSpace 2 I q) x
    have heq : (fun n => (u n).toTensor0SField x) = fun n =>
        e2.symmL ℝ x (TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
          (fun q => (u n).toTensor0SField q) (extChartAt I x x)) := by
      funext n
      have hsymm : TensorLieDeriv.tensor0SModelInChart (I := I) 2 x
            (fun q => (u n).toTensor0SField q) (extChartAt I x x) =
          (e2 ⟨x, (u n).toTensor0SField x⟩).2 := by
        dsimp only [TensorLieDeriv.tensor0SModelInChart, TensorLieDeriv.tensor0SModelAt]
        rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
      rw [hsymm, ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e2 hx_base]
      exact (e2.symmL_continuousLinearMapAt hx_base ((u n).toTensor0SField x)).symm
    rw [heq]
    exact ((e2.symmL ℝ x).continuous.tendsto (w₀ x)).comp (hw₀ x)
  have hA₀_symm : ∀ x : M, ∀ v w : TangentSpace I x, A₀_val x ![v, w] = A₀_val x ![w, v] := by
    intro x v w
    let ev1 : Tensor0SSpace 2 I x →ₗ[ℝ] ℝ :=
      { toFun := fun T => T ![v, w]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ev2 : Tensor0SSpace 2 I x →ₗ[ℝ] ℝ :=
      { toFun := fun T => T ![w, v]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev1 : Tendsto (fun n => (u n).toTensor0SField x ![v, w]) atTop (𝓝 (A₀_val x ![v, w])) :=
      ((ev1.continuous_of_finiteDimensional).tendsto _).comp (hA₀_val x)
    have hev2 : Tendsto (fun n => (u n).toTensor0SField x ![w, v]) atTop (𝓝 (A₀_val x ![w, v])) :=
      ((ev2.continuous_of_finiteDimensional).tendsto _).comp (hA₀_val x)
    have hfun : (fun n => (u n).toTensor0SField x ![v, w]) =
        fun n => (u n).toTensor0SField x ![w, v] := by
      funext n
      exact (u n).symm x v w
    rw [hfun] at hev1
    exact tendsto_nhds_unique hev1 hev2
  have hchart_ball : ∀ (c : M) {y₀ : E} (hy₀ : y₀ ∈ (extChartAt I c).target),
      ∃ r > 0, Metric.ball y₀ r ⊆ (extChartAt I c).target ∧
        ContDiffOn ℝ ∞ (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c A₀_val)
          (Metric.ball y₀ r) ∧
        ∀ k : ℕ, TendstoUniformlyOn
          (fun n => iteratedFDeriv ℝ k
            (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun q => (u n).toTensor0SField q)))
          (iteratedFDeriv ℝ k (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c A₀_val))
          atTop (Metric.ball y₀ r) := by
    intro c y₀ hy₀
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target c) y₀ hy₀
    let r : ℝ := R / 2
    have hr : 0 < r := half_pos hR
    let K_E : Set E := Metric.closedBall y₀ r
    let U : Set E := Metric.ball y₀ r
    have hKE : IsCompact K_E := isCompact_closedBall y₀ r
    have hKt : K_E ⊆ (extChartAt I c).target :=
      (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRsub
    have hUt : U ⊆ (extChartAt I c).target := Metric.ball_subset_closedBall.trans hKt
    have hUopen : IsOpen U := Metric.isOpen_ball
    let f : ℕ → E → Tensor0SModel 2 ℝ E := fun n =>
      TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun q => (u n).toTensor0SField q)
    let g : E → Tensor0SModel 2 ℝ E :=
      TensorLieDeriv.tensor0SModelInChart (I := I) 2 c A₀_val
    have huc : ∀ k : ℕ, UniformCauchySeqOn (fun n => iteratedFDeriv ℝ k (f n)) atTop K_E := by
      intro k
      obtain ⟨C, hC0, hbound⟩ := chart_iteratedFDeriv_le_tensor02Seminorm gRef c hKE hKt k
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy k (ε / (C + 1)) (by positivity)
      refine ⟨N, fun m hm n hn y hy => ?_⟩
      rw [dist_eq_norm]
      have hsub : f m - f n =
          TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun q => (u m - u n).toTensor0SField q) :=
        (tensor0SModelInChart_sub c (u m) (u n)).symm
      have hiter : iteratedFDeriv ℝ k (f m) y - iteratedFDeriv ℝ k (f n) y =
          iteratedFDeriv ℝ k (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun q => (u m - u n).toTensor0SField q)) y := by
        have hm' : ContDiffAt ℝ k (f m) y :=
          ((tensor0SModelInChart_contDiffOn c (u m).toTensor0SField y (hKt hy)).contDiffAt
            ((isOpen_extChartAt_target c).mem_nhds (hKt hy))).of_le
            (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
        have hn' : ContDiffAt ℝ k (f n) y :=
          ((tensor0SModelInChart_contDiffOn c (u n).toTensor0SField y (hKt hy)).contDiffAt
            ((isOpen_extChartAt_target c).mem_nhds (hKt hy))).of_le
            (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
        rw [← iteratedFDeriv_sub_apply hm' hn', hsub]
      rw [hiter]
      calc ‖iteratedFDeriv ℝ k (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
              (fun q => (u m - u n).toTensor0SField q)) y‖
          ≤ C * tensor02Seminorm gRef _ k (u m - u n) := hbound (u m - u n) y hy k (le_refl k)
        _ ≤ C * tensor02Seminorm gRef isCompact_univ k (u m - u n) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0
            simp only [tensor02Seminorm_apply]
            exact tensor02SeminormFun_le_of_forall gRef _ k (u m - u n)
              (tensor02SeminormFun_nonneg gRef Set.univ k _)
              (fun a ha z _ => tensor02CovDerivNormWith_le_tensor02SeminormFun gRef isCompact_univ
                ha (Set.mem_univ z) _)
        _ ≤ (C + 1) * tensor02Seminorm gRef isCompact_univ k (u m - u n) := by
            nlinarith [apply_nonneg (tensor02Seminorm gRef isCompact_univ k) (u m - u n)]
        _ < (C + 1) * (ε / (C + 1)) := by
            gcongr
            exact hN m hm n hn
        _ = ε := by field_simp
    have hG_exists : ∀ k : ℕ, ∀ y ∈ K_E,
        ∃ L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (Tensor0SModel 2 ℝ E),
          Tendsto (fun n => iteratedFDeriv ℝ k (f n) y) atTop (𝓝 L) := by
      intro k y hy
      have : CompleteSpace
          (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (Tensor0SModel 2 ℝ E)) :=
        completeSpace_continuousMultilinearMap k
      exact cauchySeq_tendsto_of_complete ((huc k).cauchySeq hy)
    let G : ∀ k : ℕ, E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (Tensor0SModel 2 ℝ E) :=
      fun k y => if hy : y ∈ K_E then Classical.choose (hG_exists k y hy) else 0
    have hG_unif :
        ∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (f n)) (G k) atTop U := by
      intro k
      refine ((huc k).tendstoUniformlyOn_of_tendsto fun y hy => ?_).mono
        Metric.ball_subset_closedBall
      simpa [G, hy] using Classical.choose_spec (hG_exists k y hy)
    have hf_lim : ∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
      intro y hy
      let q : M := (extChartAt I c).symm y
      let e₁ := trivializationAt E (TangentSpace I) c
      let Lq : Tensor0SSpace 2 I q →ₗ[ℝ] Tensor0SModel 2 ℝ E :=
        { toFun := fun T => T.compContinuousLinearMap (fun _ => e₁.symmL ℝ q)
          map_add' := fun T₁ T₂ => by ext v; rfl
          map_smul' := fun r T => by ext v; rfl }
      have hLq_cont : Continuous Lq := Lq.continuous_of_finiteDimensional
      have hfq : ∀ n, f n y = Lq ((u n).toTensor0SField q) := fun n => by
        dsimp [f, TensorLieDeriv.tensor0SModelInChart, TensorLieDeriv.tensor0SModelAt, Lq, q]
        change ((trivializationAt E (TangentSpace I) c).continuousMultilinearMap ℝ 2
          ⟨(extChartAt I c).symm y, (u n).toTensor0SField ((extChartAt I c).symm y)⟩).2 = _
        rw [Bundle.Trivialization.continuousMultilinearMap_apply]
        rfl
      have hgq : g y = Lq (A₀_val q) := by
        dsimp [g, TensorLieDeriv.tensor0SModelInChart, TensorLieDeriv.tensor0SModelAt, Lq, q]
        change ((trivializationAt E (TangentSpace I) c).continuousMultilinearMap ℝ 2
          ⟨(extChartAt I c).symm y, A₀_val ((extChartAt I c).symm y)⟩).2 = _
        rw [Bundle.Trivialization.continuousMultilinearMap_apply]
        rfl
      simp_rw [hfq, hgq]
      exact (hLq_cont.tendsto _).comp (hA₀_val q)
    have hg0 :
        ∀ y ∈ U, G 0 y = (continuousMultilinearCurryFin0 ℝ E (Tensor0SModel 2 ℝ E)).symm (g y) := by
      intro y hy
      have ht1 : Tendsto (fun n => iteratedFDeriv ℝ 0 (f n) y) atTop (𝓝 (G 0 y)) :=
        (hG_unif 0).tendsto_at hy
      have ht2 : Tendsto (fun n => iteratedFDeriv ℝ 0 (f n) y) atTop
          (𝓝 ((continuousMultilinearCurryFin0 ℝ E (Tensor0SModel 2 ℝ E)).symm (g y))) := by
        have hcomp : (fun n => iteratedFDeriv ℝ 0 (f n) y) =
            fun n => (continuousMultilinearCurryFin0 ℝ E (Tensor0SModel 2 ℝ E)).symm (f n y) := by
          funext n; ext v; simp [iteratedFDeriv_zero_eq_comp]
        rw [hcomp]
        exact ((continuousMultilinearCurryFin0 ℝ E
          (Tensor0SModel 2 ℝ E)).symm.continuous.tendsto _).comp (hf_lim y hy)
      exact tendsto_nhds_unique ht1 ht2
    obtain ⟨hgsmooth, heqG⟩ := uniform_limit_iteratedFDeriv_smooth hUopen
      (fun n => (tensor0SModelInChart_contDiffOn c (u n).toTensor0SField).mono hUt)
      G g hG_unif hg0
    refine ⟨r, hr, hUt, hgsmooth, fun k => ?_⟩
    exact (hG_unif k).congr_right fun y hy => (heqG k y hy).symm
  have hA₀_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E) x (A₀_val x)) := by
    intro x₀
    obtain ⟨r, hr, _, hgsmooth, _⟩ := hchart_ball x₀ (mem_extChartAt_target x₀)
    have hcontAt : ContDiffAt ℝ ∞
        (TensorLieDeriv.tensor0SModelInChart (I := I) 2 x₀ A₀_val) (extChartAt I x₀ x₀) :=
      (hgsmooth (extChartAt I x₀ x₀) (Metric.mem_ball_self hr)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    let _ := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
    let e2 := trivializationAt (Tensor0SModel 2 ℝ E) (fun q => Tensor0SSpace 2 I q) x₀
    have hx₀_base : x₀ ∈ e2.baseSet :=
      mem_baseSet_trivializationAt (Tensor0SModel 2 ℝ E) (fun q => Tensor0SSpace 2 I q) x₀
    rw [e2.contMDiffAt_section_iff hx₀_base]
    have hcomp : ContMDiffAt I 𝓘(ℝ, Tensor0SModel 2 ℝ E) ∞
        (fun x => TensorLieDeriv.tensor0SModelInChart (I := I) 2 x₀ A₀_val (extChartAt I x₀ x))
        x₀ :=
      (hcontAt.contMDiffAt).comp x₀ (contMDiffAt_extChartAt (I := I))
    refine hcomp.congr_of_eventuallyEq ?_
    refine Filter.eventuallyEq_of_mem (extChartAt_source_mem_nhds (I := I) x₀) fun x hx => ?_
    dsimp only [TensorLieDeriv.tensor0SModelInChart, TensorLieDeriv.tensor0SModelAt]
    rw [(extChartAt I x₀).left_inv hx]
  let A₀ : SymmTensor02Field I M :=
    ⟨{ toFun := A₀_val
       contMDiff_toFun := fun x₀ => hA₀_smooth x₀ }, hA₀_symm⟩
  refine ⟨A₀, SymmTensor02Field.tendsto_atTop_iff_mapCInfConvergenceOnCompacts.mpr fun c => ?_⟩
  intro K_E hKE hKt p ε hε
  choose r hr hUt _ hunif using fun y : K_E => hchart_ball c (hKt y.2)
  have hcover : K_E ⊆ ⋃ y : K_E, Metric.ball y.1 (r y) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩
  obtain ⟨T, hT⟩ := hKE.elim_finite_subcover (fun y : K_E => Metric.ball y.1 (r y))
    (fun _ => Metric.isOpen_ball) hcover
  have hpiece : ∀ y : K_E, ∃ Ny : ℕ, ∀ n ≥ Ny, ∀ i ≤ p, ∀ z ∈ Metric.ball y.1 (r y),
      mapDerivNorm i
        (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun q => (u n).toTensor0SField q))
        (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun q => A₀.toTensor0SField q))
        z ≤ ε := by
    intro y
    have hball : ∀ i : Fin (p + 1), ∃ Ni : ℕ, ∀ n ≥ Ni, ∀ z ∈ Metric.ball y.1 (r y),
        ‖iteratedFDeriv ℝ i.1 (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun q => (u n).toTensor0SField q)) z -
          iteratedFDeriv ℝ i.1 (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun q => A₀.toTensor0SField q)) z‖ < ε := by
      intro i
      have ht := Metric.tendstoUniformlyOn_iff.mp (hunif y i.1) ε hε
      rw [Filter.eventually_atTop] at ht
      obtain ⟨Ni, hNi⟩ := ht
      exact ⟨Ni, fun n hn z hz => by
        have h' := hNi n hn z hz
        rwa [dist_comm, dist_eq_norm] at h'⟩
    choose Ni hNi using hball
    refine ⟨Finset.univ.sup Ni, fun n hn i hi z hz => ?_⟩
    have hi' : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (p + 1)) ∈ Finset.univ := Finset.mem_univ _
    have hiter : iteratedFDeriv ℝ i (fun w =>
          TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun q => (u n).toTensor0SField q) w -
            TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun q => A₀.toTensor0SField q) w) z =
        iteratedFDeriv ℝ i (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun q => (u n).toTensor0SField q)) z -
          iteratedFDeriv ℝ i (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun q => A₀.toTensor0SField q)) z := by
      have hz_t : z ∈ (extChartAt I c).target := hUt y hz
      have h1 : ContDiffAt ℝ i
          (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c
            (fun q => (u n).toTensor0SField q)) z :=
        ((tensor0SModelInChart_contDiffOn c (u n).toTensor0SField z hz_t).contDiffAt
          ((isOpen_extChartAt_target c).mem_nhds hz_t)).of_le
          (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
      have h2 : ContDiffAt ℝ i
          (TensorLieDeriv.tensor0SModelInChart (I := I) 2 c (fun q => A₀.toTensor0SField q)) z :=
        ((tensor0SModelInChart_contDiffOn c A₀.toTensor0SField z hz_t).contDiffAt
          ((isOpen_extChartAt_target c).mem_nhds hz_t)).of_le
          (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
      exact iteratedFDeriv_sub_apply h1 h2
    rw [mapDerivNorm, hiter]
    exact (hNi ⟨i, Nat.lt_succ_of_le hi⟩ n ((Finset.le_sup hi').trans hn) z hz).le
  choose Ny hNy using hpiece
  refine ⟨T.sup Ny, fun n hn i hi z hz => ?_⟩
  obtain ⟨y, hyT, hzy⟩ := Set.mem_iUnion₂.mp (hT hz)
  exact hNy y n ((Finset.le_sup hyT).trans hn) i hi z hzy

end Completeness

section BaireProperty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

attribute [local instance] DifferentialGeometry.Analysis.completeSpace_of_finiteDimensional

/-- On a compact boundaryless Hausdorff smooth manifold modelled on a finite-dimensional real
normed space, `SymmTensor02Field I M` is completely pseudometrizable (and Hausdorff, hence a
completely metrizable Fréchet space). -/
instance instIsCompletelyPseudoMetrizableSpaceSymmTensor02Field [I.Boundaryless] :
    _root_.TopologicalSpace.IsCompletelyPseudoMetrizableSpace (SymmTensor02Field I M) := by
  let : UniformSpace (SymmTensor02Field I M) :=
    IsTopologicalAddGroup.rightUniformSpace (SymmTensor02Field I M)
  have : IsUniformAddGroup (SymmTensor02Field I M) := isUniformAddGroup_of_addCommGroup
  have : (𝓤 (SymmTensor02Field I M)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact _root_.TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable

/-- `SymmTensor02Field I M` is a Baire space on compact boundaryless `M`. -/
instance instBaireSpaceSymmTensor02Field [I.Boundaryless] :
    BaireSpace (SymmTensor02Field I M) :=
  BaireSpace.of_completelyPseudoMetrizable

/-- `Met I M` is a Baire space on compact boundaryless `M` (as an open subspace of the Fréchet
space `SymmTensor02Field I M`). -/
instance instBaireSpaceMet [I.Boundaryless] : BaireSpace (Met I M) :=
  Met.isOpenEmbedding_toSymmTensor02Field.baireSpace

/-- Every open subset of `SymmTensor02Field I M` is a Baire space
(`paper/generic-type-i.tex`, line 514). -/
theorem isOpen_baireSpace_symmTensor02Field [I.Boundaryless]
    {U : Set (SymmTensor02Field I M)} (hU : IsOpen U) :
    BaireSpace U :=
  hU.baireSpace

/-- Every open subset `U ⊆ Met I M` (in particular every nonempty open subset `X` of smooth metrics)
is a Baire space (`paper/generic-type-i.tex`, line 514). -/
theorem isOpen_baireSpace_met [I.Boundaryless]
    {U : Set (Met I M)} (hU : IsOpen U) :
    BaireSpace U :=
  hU.baireSpace

end BaireProperty

end DifferentialGeometry.SpaceOfMetrics
