/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPointChildren

/-! # Child (1b) of Claim `Cl_x_p_i_existence`: zeros of the splitting map near the plane

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7229. Proof of the frozen `WeakBckwdsDevChartZeroStatement`
(`WeakBckwdsDevFarPointChildren.lean`).

Write `gⱼ(z) = yᵢⱼ(Tᵢ, ψᵢ z) - z_{j+2}`. On `K = B̄(0, R + 1)`, eventually `K ⊆ Uᵢ` (so the
`gⱼ` are differentiable there) and `|gⱼ| ≤ δ`, `‖Dgⱼ‖ ≤ δ` (`SplitCoordinatesConverge` with
`m = 0, 1`). For `w` in the plane, the map `Φ z = w - Σⱼ gⱼ(z) e_{j+2}` sends `B̄(w, 1/2)` into
itself and is `1/4`-Lipschitz there (mean value inequality), so Banach's fixed point theorem
gives `z = Φ z`, that is `z_{j+2} = -gⱼ(z)`, i.e. `yᵢⱼ(Tᵢ, ψᵢ z) = 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Perturbed coordinate zeros by contraction.** If the errors `gⱼ` are differentiable with
`|gⱼ| ≤ δ` and `‖Dgⱼ‖ ≤ δ` on `B̄(w, 1/2)`, where `(n - 2) δ ≤ 1/4` and `w` has vanishing last
`n - 2` coordinates, then some `z ∈ B̄(w, 1/2)` has `z_{j+2} + gⱼ(z) = 0` for all `j`. -/
theorem weakBckwdsDev_exists_coord_zero {n : ℕ}
    (g : Fin (n - 2) → EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n))
    (hw : ∀ j : Fin (n - 2), w ⟨j.1 + 2, by omega⟩ = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδk : ((n - 2 : ℕ) : ℝ) * δ ≤ 1 / 4)
    (hdiff : ∀ x ∈ closedBall w (1 / 2), ∀ j, DifferentiableAt ℝ (g j) x)
    (hC0 : ∀ x ∈ closedBall w (1 / 2), ∀ j, |g j x| ≤ δ)
    (hC1 : ∀ x ∈ closedBall w (1 / 2), ∀ j, ‖fderiv ℝ (g j) x‖ ≤ δ) :
    ∃ z : EuclideanSpace ℝ (Fin n), ‖z - w‖ ≤ 1 / 2 ∧
      ∀ j : Fin (n - 2), z ⟨j.1 + 2, by omega⟩ + g j z = 0 := by
  set s := closedBall w (1 / 2 : ℝ)
  let e : Fin (n - 2) → EuclideanSpace ℝ (Fin n) := fun j =>
    PiLp.single 2 (⟨j.1 + 2, by omega⟩ : Fin n) (1 : ℝ)
  have he : ∀ j, ‖e j‖ = 1 := fun j => by simp [e, PiLp.norm_single]
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
    w - ∑ j, g j z • e j
  -- the norm of a combination of the `e j`
  have hsum : ∀ c : Fin (n - 2) → ℝ, (∀ j, |c j| ≤ δ) →
      ‖∑ j, c j • e j‖ ≤ ((n - 2 : ℕ) : ℝ) * δ := by
    intro c hc
    calc ‖∑ j, c j • e j‖ ≤ ∑ j, ‖c j • e j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n - 2), δ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, he, mul_one, Real.norm_eq_abs]
          exact hc j
      _ = ((n - 2 : ℕ) : ℝ) * δ := by simp
  have hmaps : MapsTo Φ s s := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have : Φ z - w = -∑ j, g j z • e j := by simp [Φ]
    rw [this, norm_neg]
    linarith [hsum (fun j => g j z) (fun j => hC0 z hz j)]
  have hconv : Convex ℝ s := convex_closedBall _ _
  have hlip : LipschitzOnWith (1 / 4 : ℝ≥0) Φ s := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiffΦ : Φ a - Φ b = ∑ j, (g j b - g j a) • e j := by
      simp only [Φ, sub_smul, Finset.sum_sub_distrib]
      abel
    have hab : ∀ j, |g j b - g j a| ≤ δ * ‖a - b‖ := by
      intro j
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx => hdiff x hx j)
        (fun x hx => hC1 x hx j) hconv hb ha
      rw [Real.norm_eq_abs] at this
      rw [abs_sub_comm]
      exact this
    have hnn : 0 ≤ δ * ‖a - b‖ := mul_nonneg hδ (norm_nonneg _)
    rw [hdiffΦ]
    calc ‖∑ j, (g j b - g j a) • e j‖ ≤ ∑ j, ‖(g j b - g j a) • e j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n - 2), δ * ‖a - b‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, he, mul_one, Real.norm_eq_abs]
          exact hab j
      _ = ((n - 2 : ℕ) : ℝ) * δ * ‖a - b‖ := by simp [mul_assoc]
      _ ≤ (1 / 4) * ‖a - b‖ := by gcongr
      _ = ((1 / 4 : ℝ≥0) : ℝ) * ‖a - b‖ := by norm_num
  have hcontr : ContractingWith (1 / 4 : ℝ≥0) (hmaps.restrict Φ s s) :=
    ⟨by norm_num, hlip.mapsToRestrict hmaps⟩
  have hws : w ∈ s := mem_closedBall_self (by norm_num)
  obtain ⟨z, hzs, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hws
    (edist_ne_top _ _)
  refine ⟨z, by simpa [s, dist_eq_norm] using hzs, fun j => ?_⟩
  have hz : Φ z = z := hfix
  have hcoord : (Φ z) ⟨j.1 + 2, by omega⟩ = -g j z := by
    simp only [Φ, e, PiLp.sub_apply, hw j, zero_sub, neg_inj, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single j (fun b _ hb => ?_) (by simp)]
    · simp
    · simp only [Fin.mk.injEq, ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext (by omega)) hb
  rw [hz] at hcoord
  linarith

/-- **Child (1b): zeros of the splitting map near the plane** (Bamler III, line 7229). -/
theorem weakBckwdsDevChartZero : WeakBckwdsDevChartZeroStatement.{u} E := by
  intro n _ _ Y X D ε y U ψ h R
  obtain ⟨hU, hKU, hψ, -⟩ := h.charts
  set K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R + 1) with hKdef
  have hKc : IsCompact K := isCompact_closedBall _ _
  set δ : ℝ := 1 / (4 * ((n : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδk : ((n - 2 : ℕ) : ℝ) * δ ≤ 1 / 4 := by
    have h1 : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    rw [hδdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  filter_upwards [hKU K hKc, h.coordinates K hKc 0 δ hδ, h.coordinates K hKc 1 δ hδ,
    h.window_tendsto.eventually_ge_atTop 0] with i hKi h0 h1 hD
  intro w hw hw0
  have hsub : closedBall w (1 / 2) ⊆ K := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [hKdef, mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  have hyT : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i j (X i).time) := by
    intro j
    have hm : MapsTo (fun x : (X i).data.M => ((X i).time, x)) univ
        (Icc ((X i).time - D i) (X i).time ×ˢ univ) :=
      fun _ _ => ⟨⟨by linarith, le_rfl⟩, trivial⟩
    have := (h.smooth i j).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn hm
    exact contMDiffOn_univ.mp this
  let g : Fin (n - 2) → EuclideanSpace ℝ (Fin n) → ℝ := fun j z =>
    y i j (X i).time (ψ i z) - z ⟨j.1 + 2, by omega⟩
  have hdiff : ∀ x ∈ closedBall w (1 / 2), ∀ j, DifferentiableAt ℝ (g j) x := by
    intro x hx j
    have hxU : x ∈ U i := hKi (hsub hx)
    have hψx := (hψ i).1.contMDiffAt ((hU i).1.mem_nhds hxU)
    have hc := ((hyT j).contMDiffAt.comp x hψx).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.mp hc).sub
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) ⟨j.1 + 2, by omega⟩).differentiableAt
  have hC0 : ∀ x ∈ closedBall w (1 / 2), ∀ j, |g j x| ≤ δ := by
    intro x hx j
    have := h0 x (hsub hx) j
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hC1 : ∀ x ∈ closedBall w (1 / 2), ∀ j, ‖fderiv ℝ (g j) x‖ ≤ δ := by
    intro x hx j
    have := h1 x (hsub hx) j
    rwa [norm_iteratedFDeriv_one] at this
  obtain ⟨z, hz, hz0⟩ := weakBckwdsDev_exists_coord_zero g w hw0 hδ.le hδk hdiff hC0 hC1
  refine ⟨z, hz, fun j => ?_⟩
  have := hz0 j
  simp only [g] at this
  linarith

end RicciFlow.Bamler.Structure
