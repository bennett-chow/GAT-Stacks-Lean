/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Harnack.LiYau
import DifferentialGeometry.Geometry.Metric.Family.Continuity
import Mathlib.Topology.Instances.Matrix

/-!
# Continuity of `|∇V_t|²_{g_t}` on arbitrary time sets

Regularity ingredient of the `Φ`-gradient estimate along an evolving metric (Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Theorem 3.36, Property (6)).

DifferentialGeometry's `gradSq_joint` gives joint smoothness of `(t, x) ↦ |∇V_t|²_{g_t}(x)` on
open time sets. Its `normGradSqFun_contMDiffWithinAt` treats arbitrary time sets for a fixed
metric. This file proves the time-dependent continuity statement on an arbitrary time set `S`,
such as a closed interval:

- `continuousWithinAt_normGradSqFun_family`: if the chart Gram matrices of `g_t` are jointly
  continuous on `S × (chart source)` and `V` is jointly smooth within `S × M`, then
  `(t, x) ↦ |∇V_t|²_{g_t}(x)` is continuous within `S × M`.

The proof uses the chart formula `|∇V|² = Σ G^{ki} ∂_i V ∂_k V`
(`normGradSqFun_eq_chartInvGram_sum`) and the joint smoothness of chart partials
(`partialDeriv_joint_contDiffWithinAt`). Continuity of the inverse Gram matrix comes from
`continuousAt_matrix_inv` and positive definiteness.

- `differentiableAt_of_apply_apply`: a family of continuous bilinear forms on a
  finite-dimensional space is differentiable once all its coefficients are.
-/

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic.Harnack
  (normGradSqFun_eq_chartInvGram_sum scalarOnE_jointContDiffWithinAt
    partialDeriv_joint_contDiffWithinAt)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

/-- A family of continuous bilinear forms on a finite-dimensional space is differentiable at `t`
once all its coefficients `r ↦ F r v w` are. -/
theorem differentiableAt_of_apply_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {F : ℝ → A →L[ℝ] A →L[ℝ] ℝ} {t : ℝ}
    (h : ∀ v w, DifferentiableAt ℝ (fun r => F r v w) t) : DifferentiableAt ℝ F t := by
  let φ : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ : (A →L[ℝ] ℝ) ≃L[ℝ] Fin (Module.finrank ℝ A) → ℝ :=
    (φ.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)).trans (ContinuousLinearEquiv.piRing _)
  let e₁ : (A →L[ℝ] A →L[ℝ] ℝ) ≃L[ℝ] Fin (Module.finrank ℝ A) → (A →L[ℝ] ℝ) :=
    (φ.arrowCongr (1 : (A →L[ℝ] ℝ) ≃L[ℝ] (A →L[ℝ] ℝ))).trans (ContinuousLinearEquiv.piRing _)
  let e : (A →L[ℝ] A →L[ℝ] ℝ) ≃L[ℝ]
      Fin (Module.finrank ℝ A) → Fin (Module.finrank ℝ A) → ℝ :=
    e₁.trans (ContinuousLinearEquiv.piCongrRight fun _ => e₂)
  have he : DifferentiableAt ℝ (fun r => e (F r)) t := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    exact h _ _
  have := (e.symm : (Fin (Module.finrank ℝ A) → Fin (Module.finrank ℝ A) → ℝ) →L[ℝ]
    (A →L[ℝ] A →L[ℝ] ℝ)).differentiableAt.comp t he
  have heq : ((e.symm : (Fin (Module.finrank ℝ A) → Fin (Module.finrank ℝ A) → ℝ) →L[ℝ]
      (A →L[ℝ] A →L[ℝ] ℝ)) ∘ fun r => e (F r)) = F := funext fun r => by simp
  rwa [heq] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- **Continuity of `|∇V_t|²_{g_t}` within an arbitrary time set.** If the chart Gram matrices of
`g_t` are jointly continuous on `S × (chart source)` and `V` is jointly smooth within `S × M`,
then `(t, x) ↦ |∇V_t|²_{g_t}(x)` is continuous within `S × M` at every point of `S × M`. -/
theorem continuousWithinAt_normGradSqFun_family {S : Set ℝ}
    {g : ℝ → SmoothRiemannianMetric I M}
    (hG : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (S ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (S ×ˢ univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) (x₀ : M) :
    ContinuousWithinAt (fun p : ℝ × M => normGradSqFun (I := I) (g p.1) (f p.1) p.2)
      (S ×ˢ univ) (t₀, x₀) := by
  classical
  set α : M := x₀ with hα
  have hsrc : x₀ ∈ (extChartAt I α).source := mem_extChartAt_source (I := I) α
  have hz₀ : (extChartAt I α) x₀ ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hsrc
  have hbase (z : E) (hz : z ∈ (extChartAt I α).target) :
      (extChartAt I α).symm z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa [trivializationAt_baseSet_eq_chartAt_source (I := I) α] using
      (extChartAt I α).map_target hz
  -- chart partial derivatives
  have htarget_nhd : S ×ˢ (extChartAt I α).target ∈ 𝓝[S ×ˢ Set.univ]
      (t₀, (extChartAt I α) x₀) := by
    simpa [Set.prod_inter_prod] using
      Filter.inter_mem
        (self_mem_nhdsWithin : S ×ˢ Set.univ ∈ 𝓝[S ×ˢ Set.univ] (t₀, (extChartAt I α) x₀))
        (nhdsWithin_le_nhds
          ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) α)).mem_nhds
            (show (t₀, (extChartAt I α) x₀) ∈ univ ×ˢ (extChartAt I α).target from
              ⟨Set.mem_univ t₀, hz₀⟩)))
  have hΦ := scalarOnE_jointContDiffWithinAt (I := I) S f hf α ht₀ hz₀
  have hP (i : Fin (Module.finrank ℝ E)) : ContinuousWithinAt
      (fun p : ℝ × E => partialDeriv (E := E) i (fun z : E => scalarOnE (I := I) α (f p.1) z) p.2)
      (S ×ˢ (extChartAt I α).target) (t₀, (extChartAt I α) x₀) :=
    ((partialDeriv_joint_contDiffWithinAt S (fun t z => scalarOnE (I := I) α (f t) z) ht₀
      (hΦ.mono_of_mem_nhdsWithin htarget_nhd) i).continuousWithinAt).mono
        (prod_mono subset_rfl (subset_univ _))
  -- the inverse Gram matrix
  have hmaps : MapsTo (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
      (S ×ˢ (extChartAt I α).target) (S ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    fun p hp => ⟨hp.1, hbase p.2 hp.2⟩
  have hsymm : ContinuousOn (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
      (S ×ˢ (extChartAt I α).target) :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt_symm (I := I) α).comp continuous_snd.continuousOn
        fun p hp => hp.2)
  have hGram : ContinuousWithinAt
      (fun p : ℝ × E => chartGramMatrix (g p.1) α ((extChartAt I α).symm p.2))
      (S ×ˢ (extChartAt I α).target) (t₀, (extChartAt I α) x₀) := by
    refine continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j => ?_
    exact ((hG α i j).comp hsymm hmaps) (t₀, (extChartAt I α) x₀) ⟨ht₀, hz₀⟩
  have hdet : (chartGramMatrix (g t₀) α ((extChartAt I α).symm ((extChartAt I α) x₀))).det ≠ 0 :=
    (chartGramMatrix_posDef (I := I) (g t₀) α (hbase _ hz₀)).det_pos.ne'
  have hinvAt : ContinuousAt Inv.inv
      (chartGramMatrix (g t₀) α ((extChartAt I α).symm ((extChartAt I α) x₀))) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hInv : ContinuousWithinAt
      (fun p : ℝ × E => chartInvGramMatrix (I := I) (g p.1) α ((extChartAt I α).symm p.2))
      (S ×ˢ (extChartAt I α).target) (t₀, (extChartAt I α) x₀) :=
    ContinuousAt.comp_continuousWithinAt
      (f := fun p : ℝ × E => chartGramMatrix (g p.1) α ((extChartAt I α).symm p.2))
      (x := (t₀, (extChartAt I α) x₀)) hinvAt hGram
  have hInvEntry (k i : Fin (Module.finrank ℝ E)) : ContinuousWithinAt
      (fun p : ℝ × E => chartInvGramMatrix (I := I) (g p.1) α ((extChartAt I α).symm p.2) k i)
      (S ×ˢ (extChartAt I α).target) (t₀, (extChartAt I α) x₀) :=
    (continuous_apply i).continuousAt.comp_continuousWithinAt
      ((continuous_apply k).continuousAt.comp_continuousWithinAt hInv)
  -- the chart formula
  have hsum : ContinuousWithinAt
      (fun p : ℝ × E => ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) (g p.1) α ((extChartAt I α).symm p.2) k i *
          partialDeriv (E := E) i (fun z : E => scalarOnE (I := I) α (f p.1) z) p.2 *
          partialDeriv (E := E) k (fun z : E => scalarOnE (I := I) α (f p.1) z) p.2)
      (S ×ˢ (extChartAt I α).target) (t₀, (extChartAt I α) x₀) :=
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun i _ =>
      ((hInvEntry k i).mul (hP i)).mul (hP k)
  have hformula (p : ℝ × E) (hp : p.2 ∈ (extChartAt I α).target) :
      normGradSqFun (I := I) (g p.1) (f p.1) ((extChartAt I α).symm p.2) =
        ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) (g p.1) α ((extChartAt I α).symm p.2) k i *
            partialDeriv (E := E) i (fun z : E => scalarOnE (I := I) α (f p.1) z) p.2 *
            partialDeriv (E := E) k (fun z : E => scalarOnE (I := I) α (f p.1) z) p.2 := by
    rw [normGradSqFun_eq_chartInvGram_sum (I := I) (g p.1) α (f := f p.1)
      ((extChartAt I α).symm p.2) (hbase _ hp), (extChartAt I α).right_inv hp]
  have hpull : ContinuousWithinAt
      (fun p : ℝ × E => normGradSqFun (I := I) (g p.1) (f p.1) ((extChartAt I α).symm p.2))
      (S ×ˢ (extChartAt I α).target) (t₀, (extChartAt I α) x₀) :=
    hsum.congr (fun p hp => hformula p hp.2) (hformula _ hz₀)
  -- back to the manifold
  have hφ : ContinuousWithinAt (fun p : ℝ × M => (p.1, (extChartAt I α) p.2))
      (S ×ˢ (extChartAt I α).source) (t₀, x₀) :=
    (continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) α).comp
      continuousAt_snd)).continuousWithinAt
  have hcomp := ContinuousWithinAt.comp
    (f := fun p : ℝ × M => (p.1, (extChartAt I α) p.2)) (x := (t₀, x₀)) hpull hφ
    (fun (p : ℝ × M) (hp : p ∈ S ×ˢ (extChartAt I α).source) =>
      (⟨hp.1, (extChartAt I α).map_source hp.2⟩ :
        (p.1, (extChartAt I α) p.2) ∈ S ×ˢ (extChartAt I α).target))
  have hsource_nhd : S ×ˢ (extChartAt I α).source ∈ 𝓝[S ×ˢ univ] (t₀, x₀) := by
    refine mem_nhdsWithin.mpr ⟨univ ×ˢ (extChartAt I α).source,
      isOpen_univ.prod (isOpen_extChartAt_source (I := I) α), ⟨mem_univ _, hsrc⟩, ?_⟩
    exact fun p hp => ⟨hp.2.1, hp.1.2⟩
  refine (hcomp.congr (fun p hp => ?_) ?_).mono_of_mem_nhdsWithin hsource_nhd
  · change normGradSqFun (I := I) (g p.1) (f p.1) p.2 =
      normGradSqFun (I := I) (g p.1) (f p.1) ((extChartAt I α).symm ((extChartAt I α) p.2))
    rw [(extChartAt I α).left_inv hp.2]
  · change normGradSqFun (I := I) (g t₀) (f t₀) x₀ =
      normGradSqFun (I := I) (g t₀) (f t₀) ((extChartAt I α).symm ((extChartAt I α) x₀))
    rw [(extChartAt I α).left_inv hsrc]

/-- **Closed-set version of `gradSq_joint`, continuity form.** Under the hypotheses of
`continuousWithinAt_normGradSqFun_family`, `(t, x) ↦ |∇V_t|²_{g_t}(x)` is continuous on
`S × M`. -/
theorem continuousOn_normGradSqFun_family {S : Set ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (S ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (S ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => normGradSqFun (I := I) (g p.1) (f p.1) p.2) (S ×ˢ univ) :=
  fun p hp => continuousWithinAt_normGradSqFun_family hG hf hp.1 p.2

end RicciFlow.Analysis.Heat.SmoothKernel

end
