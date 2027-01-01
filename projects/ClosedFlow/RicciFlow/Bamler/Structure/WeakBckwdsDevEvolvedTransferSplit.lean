/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedChartsSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofC

/-! # Child (B5) of the evolved charts, over its core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The frozen child is `WeakBckwdsDevChartTransferStatement`
(`WeakBckwdsDevEvolvedChartsSplit.lean`). Its last clause (pointwise convergence of the pulled
back inner products) follows from the chart clause at order `0`:

* `weakBckwdsDev_inner_tendsto_of_pullbackConverges`, proved: in the atlas chart `c` at `x`,
  `dΦⱼ(x) v = D(Φⱼ ∘ c⁻¹)(c x)(dc v)` (`weakBckwdsDev_mfderiv_eq_of_eventuallyEq`), the chart
  coefficients converge at `(c x, λ⁻¹ dc v, λ⁻¹ dc w)` (unit ball, `λ = |dc v| + |dc w| + 1`), and
  `dc⁻¹ ∘ dc = id` (`symm_comp_deriv`); rescale by `λ²`.

So (B5) rests on (B5-core) `WeakBckwdsDevChartTransferCoreStatement`: the first three clauses.
`weakBckwdsDevChartTransfer_of_core` proves (B5) over it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A bilinear form at `(r u, r u')` is `r (r β(u, u'))`. -/
theorem weakBckwdsDev_bilin_smul_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : F →L[ℝ] F →L[ℝ] ℝ) (r : ℝ) (u u' : F) : β (r • u) (r • u') = r * (r * β u u') := by
  rw [β.map_smul, smul_apply, (β u).map_smul, smul_eq_mul, smul_eq_mul]

/-- **Pointwise inner products from chart convergence.** If maps `Φⱼ` are eventually smooth on
an open `V` and `Φⱼ^* δ → g` on `V` in the chart sense (order `0` suffices), then the pulled
back inner products converge pointwise to `g` on `V`. -/
theorem weakBckwdsDev_inner_tendsto_of_pullbackConverges {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) {V : Set M} (hV : IsOpen V)
    {Φ : ℕ → M → EuclideanSpace ℝ (Fin n)}
    (hsm : ∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ j) V)
    (hconv : WeakBckwdsDevPullbackConverges g V Φ) :
    ∀ x ∈ V, ∀ v w : TangentSpace (𝓡 n) x,
      Tendsto (fun j => @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x v)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x w)) atTop
        (𝓝 (g.inner x v w)) := by
  intro x hx v w
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x with hcdef
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hxs : x ∈ c.source := mem_chart_source _ x
  have hzt : c x ∈ c.target := c.map_source hxs
  have hzx : c.symm (c x) = x := c.left_inv hxs
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 n) c x v = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 n) c x w = b := ⟨_, rfl⟩
  set lam : ℝ := ‖a‖ + ‖b‖ + 1 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamne : lam ≠ 0 := hlam0.ne'
  have ha' : ‖lam⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam0.le, inv_mul_le_iff₀ hlam0]
    linarith [norm_nonneg b]
  have hb' : ‖lam⁻¹ • b‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam0.le, inv_mul_le_iff₀ hlam0]
    linarith [norm_nonneg a]
  -- order-`0` convergence at `(c x, λ⁻¹ a, λ⁻¹ b)`
  have hK : ({c x} : Set (EuclideanSpace ℝ (Fin n))) ⊆ c.target :=
    singleton_subset_iff.mpr hzt
  have hKV : c.symm '' {c x} ⊆ V := by
    rw [image_singleton, hzx]
    exact singleton_subset_iff.mpr hx
  have hT := (tendstoUniformlyOn_of_cPConvergence
    (hconv c hc {c x} hK isCompact_singleton hKV 0)).tendsto_at
      (show (c x, lam⁻¹ • a, lam⁻¹ • b) ∈ ({c x} : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) from
        ⟨rfl, mem_closedBall_zero_iff.mpr ha', mem_closedBall_zero_iff.mpr hb'⟩)
  -- the limit value
  have hv : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) a = v := by
    rw [← ha]
    exact congrArg (fun T => T v) (hmd.symm_comp_deriv hxs)
  have hw : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) b = w := by
    rw [← hb]
    exact congrArg (fun T => T w) (hmd.symm_comp_deriv hxs)
  have hlim : lam ^ 2 * limitMetricCoord g c (0, (c x, lam⁻¹ • a, lam⁻¹ • b)) =
      g.inner x v w := by
    have e : limitMetricCoord g c (0, (c x, lam⁻¹ • a, lam⁻¹ • b)) =
        g.inner (c.symm (c x)) (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) (lam⁻¹ • a))
          (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) (lam⁻¹ • b)) := rfl
    have hDa : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) (lam⁻¹ • a) =
        lam⁻¹ • (v : EuclideanSpace ℝ (Fin n)) := by
      have h := (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).map_smul lam⁻¹ a
      rw [hv] at h
      exact h
    have hDb : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) (lam⁻¹ • b) =
        lam⁻¹ • (w : EuclideanSpace ℝ (Fin n)) := by
      have h := (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).map_smul lam⁻¹ b
      rw [hw] at h
      exact h
    rw [e, hDa, hDb]
    have hβ := weakBckwdsDev_bilin_smul_smul (F := EuclideanSpace ℝ (Fin n))
      (g.inner (c.symm (c x))) lam⁻¹ v w
    calc lam ^ 2 * _ = lam ^ 2 * (lam⁻¹ * (lam⁻¹ * g.inner (c.symm (c x)) v w)) :=
          congrArg (lam ^ 2 * ·) hβ
      _ = g.inner x v w := by
          rw [hzx]
          field_simp
  -- the eventual identity
  have hev : ∀ᶠ j in atTop, lam ^ 2 * weakBckwdsDevPullbackCoord (Φ j) c
      (c x, lam⁻¹ • a, lam⁻¹ • b) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x v)
        (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ j) x w) := by
    filter_upwards [hsm] with j hj
    have hd : DifferentiableAt ℝ (fun z => Φ j (c.symm z)) (c x) :=
      (weakBckwdsDev_contDiffAt_comp_symm hV hj hc hzt (by rw [hzx]; exact hx)).differentiableAt
        (by simp)
    have heq : Φ j =ᶠ[𝓝 x] fun y => (fun z => Φ j (c.symm z)) (c y) := by
      filter_upwards [c.open_source.mem_nhds hxs] with y hy
      rw [c.left_inv hy]
    rw [weakBckwdsDev_mfderiv_eq_of_eventuallyEq hc hxs hd heq v,
      weakBckwdsDev_mfderiv_eq_of_eventuallyEq hc hxs hd heq w, ha, hb]
    change lam ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
        (fderiv ℝ (fun z => Φ j (c.symm z)) (c x) (lam⁻¹ • a))
        (fderiv ℝ (fun z => Φ j (c.symm z)) (c x) (lam⁻¹ • b)) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (fderiv ℝ (fun z => Φ j (c.symm z)) (c x) a)
        (fderiv ℝ (fun z => Φ j (c.symm z)) (c x) b)
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, real_inner_smul_left,
      real_inner_smul_right]
    field_simp
  rw [← hlim]
  exact (hT.const_mul (lam ^ 2)).congr' hev

variable (E) in
/-- **Child (B5-core): transfer through almost Euclidean charts, chart clauses** (generic in
the rows; line 7292). The hypotheses of (B5) give maps `Φⱼ`, eventually smooth on `V`,
pointwise bounded on `V`, with `Φⱼ^* δ → g` smoothly on `V` in every chart.

*Why true.* As for (B5): `Φⱼ = χ_{m(j)} · ψⱼ⁻¹ ∘ Fⱼ` along a compact exhaustion of `V`, the
inverse function theorem for `ψⱼ` (`dψⱼ` eventually invertible on each `B̄(0, ρ)`,
`finrank E = n`), and the Christoffel bootstrap for `Aⱼ = ψⱼ⁻¹ ∘ Fⱼ ∘ c⁻¹`, which is an isometry
from `(Fⱼ ∘ c⁻¹)^* g_{Tⱼ} → g_c` to `hⱼ = ψⱼ^* g_{Tⱼ} → δ`.

*Refute note.* `n = 0` is trivial; the cutoff is needed (see (B5)). -/
def WeakBckwdsDevChartTransferCoreStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n →
  ∀ (Z : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ j, (Z j).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ j, EuclideanSpace ℝ (Fin n) → (Z j).data.M),
  EuclideanChartsConverge Z n T p U ψ →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (V : Set M), IsOpen V →
  ∀ F : ∀ j, M → (Z j).data.M,
    (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (F j) V) →
    WeakBckwdsDevRowPullbackConverges g V Z T F →
    (∀ K ⊆ V, IsCompact K → ∃ ρ : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
      ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ψ j v = F j w) →
    ∃ Φ : ℕ → M → EuclideanSpace ℝ (Fin n),
      (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ j) V) ∧
      (∀ x ∈ V, ∃ C : ℝ, ∀ᶠ j in atTop, ‖Φ j x‖ ≤ C) ∧
      WeakBckwdsDevPullbackConverges g V Φ

/-- **(B5) over (B5-core).** The last clause is
`weakBckwdsDev_inner_tendsto_of_pullbackConverges`. -/
theorem weakBckwdsDevChartTransfer_of_core
    (h : WeakBckwdsDevChartTransferCoreStatement.{u} E) :
    WeakBckwdsDevChartTransferStatement.{u} E := by
  intro n hdim Z T p U ψ hch M _ _ _ _ _ g V hV F hF hconv hanch
  obtain ⟨Φ, hsm, hbd, hpc⟩ := h n hdim Z T p U ψ hch M g V hV F hF hconv hanch
  exact ⟨Φ, hsm, hbd, hpc, weakBckwdsDev_inner_tendsto_of_pullbackConverges g hV hsm hpc⟩

end RicciFlow.Bamler.Structure
