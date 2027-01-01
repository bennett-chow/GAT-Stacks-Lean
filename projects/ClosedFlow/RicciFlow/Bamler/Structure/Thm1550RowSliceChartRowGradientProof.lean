/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartSplitJetProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartGradientIdentityProof

/-! # Theorem 15.50 (iv): the row gradient pairing through `ψ_j ∘ c'⁻¹`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`thm1550RowSliceChartGradientIdentity` proves the row child
`Thm1550RowSliceChartGradientIdentityStatement E k` (`Thm1550RowSliceChartLocalChildren.lean`).
Eventually `ψ_j` is smooth, injective and a local diffeomorphism on an open `V ⊇ supp w`
(`thm1550RTR_eventually_embedding`) and `y_j(T_j + s)` is smooth (band). At `q = c'⁻¹ z`,
`q ∈ supp w`, put `χ = ψ_j ∘ c'⁻¹` and `L = dχ(z)`, bijective. Near `z`,
`w ∘ c'⁻¹ = e_j ∘ χ` (`thm1550Transplant_apply_of_injOn`), so by the chain rule
`∂_a w̃ = g_j(∇e_j, L e_a)` and `∂_b ỹ_j = g_j(∇y_j, L e_b)`
(`thm1550RRG_fderiv_comp_eq_inner`); the pairing is then the linear algebra
`thm1550RRG_inner_eq_rsclGrad` (the computation of `rscl_grad_identity_at`, for any
inner product `B` and bijective `L`).

With `thm1550RowSliceChartSplitJet` this closes `thm1550RowSliceGradientChartLocal` and
`thm1550RowSliceGradientConvergence`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Linear algebra -/

/-- **The gradient pairing in a frame.** For a symmetric positive definite form `B` on `V` and a
bijective `L : ℝᵈ → V`, with `G_ab = B(L e_a, L e_b)`, `α_a = B(X, L e_a)`, `β_b = B(Y, L e_b)`:
`B(X, Y) = G^{ab} α_a β_b`. -/
theorem thm1550RRG_inner_eq_rsclGrad {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] V)
    (hinj : Function.Injective L) (hsurj : Function.Surjective L) (X Y : V)
    (G : Fin d → Fin d → ℝ) (α β : Fin d → ℝ)
    (hG : ∀ a b, G a b = B (L (rsclE a)) (L (rsclE b)))
    (hα : ∀ a, α a = B X (L (rsclE a))) (hβ : ∀ b, β b = B Y (L (rsclE b))) :
    B X Y = rsclGrad G α β := by
  classical
  obtain ⟨v, hv⟩ := hsurj Y
  set vv : Fin d → ℝ := fun c => v c with hvv
  set Gm : Matrix (Fin d) (Fin d) ℝ := Matrix.of G with hGm
  have hdet : Gm.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hGu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hquad : ∑ a', ∑ b', u a' * Gm a' b' * u b' = ∑ a', u a' * Gm.mulVec u a' := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => by ring
    have hq0 : ∑ a', ∑ b', u a' * Gm a' b' * u b' = 0 := by
      rw [hquad, hGu]
      simp
    have hq0' : ∑ a', ∑ b', u a' * B (L (rsclE a')) (L (rsclE b')) * u b' = 0 := by
      simpa only [hGm, Matrix.of_apply, hG] using hq0
    rw [lrgcsp_gram_quad B L (fun k => rsclE k) u] at hq0'
    have hw : (∑ k, u k • rsclE k) ≠ 0 := by
      intro hzero
      have hz' : ∀ k, u k = 0 := Fintype.linearIndependent_iff.1
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent u
        (by simpa [EuclideanSpace.basisFun_apply, rsclE] using hzero)
      exact hu (funext hz')
    have hLw : L (∑ k, u k • rsclE k) ≠ 0 := fun hzero =>
      hw (hinj (hzero.trans (map_zero L).symm))
    have hp := hpos _ hLw
    linarith
  have hAG : Gm⁻¹ * Gm = 1 := Matrix.nonsing_inv_mul Gm (isUnit_iff_ne_zero.2 hdet)
  have hexp : ∀ (x : V) (w : EuclideanSpace ℝ (Fin d)),
      B x (L w) = ∑ c, w c * B x (L (rsclE c)) := by
    intro x w
    conv_lhs => rw [← rscl_sum_smul_single w]
    rw [map_sum]
    refine (map_sum (B x) (fun c => L (w c • rsclE c)) Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    exact (B x).map_smul (w c) (L (rsclE c))
  have hβ' : β = Gm *ᵥ vv := by
    funext b
    rw [hβ, hsymm, ← hv, hexp]
    simp only [Matrix.mulVec, dotProduct, hGm, Matrix.of_apply, hG, hvv]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  calc B X Y = B X (L v) := by rw [hv]
    _ = ∑ c, v c * B X (L (rsclE c)) := hexp _ _
    _ = ∑ c, v c * α c := Finset.sum_congr rfl fun c _ => by rw [hα c]
    _ = α ⬝ᵥ (Gm⁻¹ *ᵥ β) := by
      rw [hβ', Matrix.mulVec_mulVec, hAG, Matrix.one_mulVec]
      simp only [dotProduct, hvv]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    _ = rsclGrad G α β := by
      simp only [rsclGrad, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ## The chain rule into a row -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The chain rule through a map into a Riemannian manifold:**
`∂_v (F ∘ χ)(z) = g(∇F, dχ(z) v)`. -/
theorem thm1550RRG_fderiv_comp_eq_inner {d : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P] (g : SmoothRiemannianMetric 𝓘(ℝ, E) P)
    {χ : EuclideanSpace ℝ (Fin d) → P} {F : P → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F (χ z))
    (hχ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) χ z) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (F ∘ χ) z v =
      g.inner (χ z) (gradientFun g F (χ z)) (mfderiv (𝓡 d) 𝓘(ℝ, E) χ z v) := by
  have h := mvfderiv_comp_apply z hF hχ v
  rw [mvfderiv_eq_fderiv] at h
  rw [inner_gradientFun, ← h]
  rfl

/-! ## The child -/

/-- **Row child (gradient identity through `ψ_j ∘ c'⁻¹`), proved.** -/
theorem thm1550RowSliceChartGradientIdentity {k : ℕ} :
    Thm1550RowSliceChartGradientIdentityStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M _ hS hI hIn hcompat D ξ hξ c s hs hpts l w hw hwc c' hc'
  rcases isEmpty_or_nonempty c.Carrier with hE | ⟨⟨q₁⟩⟩
  · exact Eventually.of_forall fun j q => (hE.false q).elim
  have hs0 : s < 0 := (hpts q₁).2.2
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  obtain ⟨V, hVo, hwV, hev⟩ :=
    thm1550RTR_eventually_embedding D c hs (fun q => hstar (hpts q)) hwc
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  have hξt := hξ.tendsto_atTop
  filter_upwards [hξt.eventually hev, thm1550RSJ_eventually_splitting_contMDiff hlim hy
    (hZ.1.comp hξ).tendsto_atTop hs0 l] with j ⟨hsm, hinj, hloc, _⟩ hyP
  intro q hq hqw
  set g := (Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s)
  set ψ := thm1550SliceMap D (ξ j) c hs
  set e := thm1550Transplant ψ (tsupport w) w
  have hed : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ e :=
    thm1550Transplant_contMDiff hVo hsm hinj (fun q hq => hloc q (hwV hq)) hw hwc hwV
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ c'.target, c'.symm z = q :=
    ⟨c' q, c'.map_source hq, c'.left_inv hq⟩
  rw [c'.right_inv hz]
  have hqV : c'.symm z ∈ V := hwV hqw
  have hzs : z ∈ c'.symm.source := by rw [c'.symm_source]; exact hz
  have hcsd : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm z := hmd.symm.mdifferentiableAt hzs
  have hψd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) ψ (c'.symm z) :=
    (hsm.contMDiffAt (hVo.mem_nhds hqV)).mdifferentiableAt (by simp)
  have hχd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) (ψ ∘ c'.symm) z := hψd.comp z hcsd
  -- the differential of `χ = ψ ∘ c'⁻¹` is bijective
  have hl := hloc _ hqV
  set Lψ := hl.mfderivToContinuousLinearEquiv (by simp)
  have hLc := hmd.symm.mfderiv_bijective hzs
  have hcomp : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (ψ ∘ c'.symm) z =
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) ψ (c'.symm z)).comp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z) := mfderiv_comp z hψd hcsd
  have hinjL : Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (ψ ∘ c'.symm) z) := by
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact Lψ.injective.comp hLc.1
  have hsurjL : Function.Surjective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (ψ ∘ c'.symm) z) := by
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact Lψ.surjective.comp hLc.2
  -- `w ∘ c'⁻¹ = e ∘ χ` near `z`
  have heq : w ∘ c'.symm =ᶠ[𝓝 z] e ∘ (ψ ∘ c'.symm) := by
    have hcz : ContinuousAt c'.symm z := c'.continuousOn_symm.continuousAt
      (c'.open_target.mem_nhds hz)
    filter_upwards [hcz.preimage_mem_nhds (hVo.mem_nhds hqV)] with z' hz'
    exact (thm1550Transplant_apply_of_injOn hinj hwV
      (fun _ h => image_eq_zero_of_notMem_tsupport h) hz').symm
  refine thm1550RRG_inner_eq_rsclGrad (g.inner (ψ (c'.symm z))) (g.symm _) (g.pos _)
    (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (ψ ∘ c'.symm) z) hinjL hsurjL _ _ _ _ _
    (fun _ _ => rfl) (fun a => ?_) (fun b => ?_)
  · change fderiv ℝ (w ∘ c'.symm) z (rsclE a) = _
    rw [heq.fderiv_eq]
    exact thm1550RRG_fderiv_comp_eq_inner g ((hed _).mdifferentiableAt (by simp)) hχd _
  · change fderiv ℝ (y (φ (ξ j)) l ((Z (φ (ξ j))).T + s) ∘ (ψ ∘ c'.symm)) z (rsclE b) = _
    exact thm1550RRG_fderiv_comp_eq_inner g ((hyP _).mdifferentiableAt (by simp)) hχd _

/-! ## The gradient side, closed -/

/-- **`Thm1550RowSliceGradientChartLocalStatement`, proved.** -/
theorem thm1550RowSliceGradientChartLocal {k : ℕ} :
    Thm1550RowSliceGradientChartLocalStatement.{u} E k :=
  thm1550RowSliceGradientChartLocal_of_rowChildren thm1550RowSliceChartSplitJet
    thm1550RowSliceChartGradientIdentity

/-- **`Thm1550RowSliceGradientConvergenceStatement`, proved.** -/
theorem thm1550RowSliceGradientConvergence {k : ℕ} :
    Thm1550RowSliceGradientConvergenceStatement.{u} E k :=
  thm1550RowSliceGradientConvergence_of_children thm1550RowSliceGradientChartLocal

end RicciFlow.Bamler.Structure
