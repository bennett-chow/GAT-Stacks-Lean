/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMetricLieSplit

/-! # (A-i-1a) joint differentiability of the metric along the flow (Theorem 15.69), proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
The child (A-i-1a) `Thm1569FlowMetricJointDiffStatement` (`Thm1569FlowMetricLieSplit.lean`) is
proved here (`thm1569FlowMetricJointDiff`), with no open children:

* `IsRicciFlowOn.locallySmooth` on a slab `[s + t - δ/2, s + t + δ/2] ⊆ J` gives a smooth local
  extension `l` of the bilinear-form section `(a, x) ↦ g_a(x)` near `(s + t, Φ_t y)`;
* `ContMDiffAt.mfderiv` (parametric derivative of the jointly smooth `Φ`) read through the
  tangent-bundle trivialization at `Φ_t y` makes `q ↦ ⟨Φ_{q.2} y, d_y Φ_{q.2} w⟩` a smooth map
  into the tangent bundle;
* `ContMDiffAt.clm_bundle_apply₂` makes `q ↦ l(q.1, Φ_{q.2} y)(V, V)` smooth, and it agrees
  with `g_{q.1}(Φ_{q.2} y)(V, V)` near `(s + t, t)`.

Corollary: `hmass′` (Theorem 15.69 backward cutoff mass) over (A-i-1b)
`Thm1569FrozenMetricLieStatement` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(A-i-1a) holds**: `G(a, r) = g_a(Φ_r y)(V_r, V_r)` is jointly differentiable at
`(s + t, t)`. -/
theorem thm1569FlowMetricJointDiff : Thm1569FlowMetricJointDiffStatement.{u} := by
  intro d M _ _ _ _ _ g J F hJo hRF _hFs W ε Φ hWo _hΦ0 hΦ hΦs s y hy w t ht
  set p : M := Φ (s, y) t with hp
  have hJst : s + t ∈ J := (hΦ (s, y) hy t ht).1.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJo (s + t) hJst
  have hc : s + t - δ / 2 ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hd : s + t + δ / 2 ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨U, hU, l, hl, hlg⟩ := hRF.locallySmooth (s + t - δ / 2) hc (s + t + δ / 2) hd
    (by linarith) (s + t, p) ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  -- the base map and the vector field along it
  let b : ℝ × ℝ → M := fun q => Φ (s, y) q.2
  let V : (r : ℝ) → TangentSpace (𝓡 d) (Φ (s, y) r) := fun r =>
    mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) r) y w
  have hΦsAt : ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun v : (ℝ × M) × ℝ => Φ v.1 v.2) ((s, y), t) :=
    hΦs.contMDiffAt ((hWo.prod isOpen_Ioo).mem_nhds ⟨hy, ht⟩)
  have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ => ((s, y), q.2)) (s + t, t) :=
    contMDiffAt_const.prodMk contMDiffAt_snd
  have hb : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞ b (s + t, t) :=
    ContMDiffAt.comp (g := fun v : (ℝ × M) × ℝ => Φ v.1 v.2)
      (f := fun q : ℝ × ℝ => ((s, y), q.2)) (s + t, t) hΦsAt hin
  have hβ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞
      (fun q : ℝ × ℝ => (q.1, b q)) (s + t, t) :=
    contMDiffAt_fst.prodMk hb
  -- the metric extension along the base map
  have hσ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∞
      (fun q : ℝ × ℝ => (⟨b q, l (q.1, b q)⟩ : TotalSpace
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (fun x : M => TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ)))
      (s + t, t) :=
    (hl.contMDiffAt hU).comp (s + t, t) hβ
  -- the parametric derivative of the flow, read in the trivialization at `p`
  have hf : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod (𝓡 d)) (𝓡 d) ∞
      (Function.uncurry fun (q : ℝ × ℝ) (x : M) => Φ (s, x) q.2) ((s + t, t), y) :=
    ContMDiffAt.comp (g := fun v : (ℝ × M) × ℝ => Φ v.1 v.2)
      (f := fun z : (ℝ × ℝ) × M => ((s, z.2), z.1.2)) ((s + t, t), y) hΦsAt
      ((contMDiffAt_const.prodMk contMDiffAt_snd).prodMk contMDiffAt_fst.snd)
  have hdf := ContMDiffAt.mfderiv (I := 𝓡 d) (I' := 𝓡 d)
    (fun (q : ℝ × ℝ) (x : M) => Φ (s, x) q.2) (fun _ => y) hf contMDiffAt_const
    (m := ∞) (by simp)
  let e₀ := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) y
  let e₁ := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) p
  have hy0 : y ∈ e₀.baseSet := mem_baseSet_trivializationAt _ (TangentSpace (𝓡 d)) y
  have hev : (fun q : ℝ × ℝ => (e₁ ⟨b q, V q.2⟩).2) =ᶠ[𝓝 (s + t, t)]
      fun q => inTangentCoordinates (𝓡 d) (𝓡 d) (fun _ : ℝ × ℝ => y)
        (fun q : ℝ × ℝ => Φ (s, y) q.2)
        (fun q : ℝ × ℝ => mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) q.2) y) (s + t, t) q
        (e₀ ⟨y, w⟩).2 := by
    filter_upwards [hb.continuousAt.preimage_mem_nhds (e₁.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ (TangentSpace (𝓡 d)) p))] with q hq
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
    change _ = e₁.continuousLinearMapAt ℝ (b q)
      (mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) q.2) y (e₀.symmL ℝ y (e₀ ⟨y, w⟩).2))
    rw [e₀.symmL_apply hy0, e₀.symm_apply_apply_mk hy0,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₁ hq]
  have hv : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun q : ℝ × ℝ => (⟨b q, V q.2⟩ : TangentBundle (𝓡 d) M)) (s + t, t) := by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨hb, (hdf.clm_apply contMDiffAt_const).congr_of_eventuallyEq hev⟩
  -- the scalar `l(q.1, b q)(V, V)` is smooth
  have happ := ContMDiffAt.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin d))
    (F₂ := EuclideanSpace ℝ (Fin d)) (F₃ := ℝ) (E₁ := TangentSpace (𝓡 d))
    (E₂ := TangentSpace (𝓡 d)) (E₃ := fun _ : M => ℝ) hσ hv hv
  rw [Bundle.contMDiffAt_totalSpace] at happ
  have hH : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ℝ => l (q.1, b q) (V q.2) (V q.2)) (s + t, t) := happ.2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hH
  have hH' := contMDiffAt_iff_contDiffAt.1 hH
  -- it agrees with `G` near `(s + t, t)`
  have hGev : (fun q : ℝ × ℝ => (g q.1).inner (Φ (s, y) q.2) (V q.2) (V q.2)) =ᶠ[𝓝 (s + t, t)]
      fun q => l (q.1, b q) (V q.2) (V q.2) := by
    filter_upwards [hβ.continuousAt.preimage_mem_nhds hU,
      continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show s + t - δ / 2 < (s + t, t).1 by simp; linarith)
          (show (s + t, t).1 < s + t + δ / 2 by simp; linarith))] with q hqU hqI
    rw [hlg (q.1, b q) hqU ⟨Ioo_subset_Icc_self hqI, mem_univ _⟩]
  exact (hH'.differentiableAt (by simp)).congr_of_eventuallyEq hGev

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`hmass′` (Theorem 15.69 backward cutoff mass) over (A-i-1b) alone**:
`thm1569BackwardCutoffMass'_of_flowMetricLieChildren` with (A-i-1a) from
`thm1569FlowMetricJointDiff`. -/
theorem thm1569BackwardCutoffMass'_of_frozenMetricLie {n Δ : ℕ}
    (hF : Thm1569FrozenMetricLieStatement.{u}) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_flowMetricLieChildren E thm1569FlowMetricJointDiff hF

end RicciFlow.Bamler.Structure
