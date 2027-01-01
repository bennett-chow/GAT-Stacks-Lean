/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordPDEProof
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionPiece
import RicciFlow.Bamler.Structure.LimitRowGlueChartGramSymmPos

/-! # Child (a2-iii-4): eventual uniform ellipticity of the chart coefficients, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.

`centredChartCoordElliptic` proves `CentredChartCoordEllipticStatement E`
(`CentredChartFamilyCoordPDEProof.lean`). On a compact `K ⊆ ch.target × (a, b)` the points
`(s, x₁, e_k, e_l)` lie in the chart region over `ℛ*` (`limitRowRegularStar`), so the `C⁰` part
of `Dg.joint_metric` makes the entries of `Gᵢ` uniformly `ε`-close to those of the chart Gram
matrix `G^∞` on `K`. `G^∞` is continuous (`lrgt_contDiffAt_chartMetricCoord`) and positive
definite (`c.metric s` is Riemannian and `dch⁻¹` is injective), so its quadratic form is
`≥ m |η|²` on `K` and its entries are bounded. Hence `Gᵢ η · η ≥ (m/2) |η|²` and `|Gᵢ| ≤ C`
eventually, and the linear algebra lemma `ccpe_inv_quad_lower` gives the bound for `Gᵢ⁻¹`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Linear algebra -/

/-- **Inverse of a coercive bounded matrix.** If `μ |η|² ≤ η · G η` and `|G_ab| ≤ C`, then
`G⁻¹` is coercive with constant `μ / (d² C² + 1)`: with `η = G⁻¹ ξ`, `ξ · G⁻¹ ξ = η · G η` and
`|ξ|² = |G η|² ≤ d² C² |η|²`. -/
theorem ccpe_inv_quad_lower {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) {μ C : ℝ} (hμ : 0 < μ)
    (hlow : ∀ η : Fin d → ℝ, μ * ∑ k, η k ^ 2 ≤ ∑ a, ∑ b, η a * G a b * η b)
    (hent : ∀ a b, |G a b| ≤ C) (ξ : Fin d → ℝ) :
    μ / ((d : ℝ) ^ 2 * C ^ 2 + 1) * ∑ k, ξ k ^ 2 ≤ ∑ k, ∑ l, G⁻¹ k l * ξ k * ξ l := by
  classical
  have hquad : ∀ v : Fin d → ℝ, ∑ a, ∑ b, v a * G a b * v b = ∑ a, v a * G.mulVec v a := by
    intro v
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hq : ∑ a, ∑ b, v a * G a b * v b = 0 := by
      rw [hquad, hGv]
      simp
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    have hk2 : 0 < v k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))
    have hpos : 0 < ∑ k, v k ^ 2 := lt_of_lt_of_le hk2
      (Finset.single_le_sum (f := fun k => v k ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ k))
    have h1 := hlow v
    rw [hq] at h1
    nlinarith
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
  obtain ⟨η, hη⟩ : ∃ η, η = G⁻¹.mulVec ξ := ⟨_, rfl⟩
  have hGη : G.mulVec η = ξ := by
    rw [hη, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hξa : ∀ a, ξ a = ∑ b, G a b * η b := fun a => by
    rw [← hGη]
    rfl
  have hQ : ∑ k, ∑ l, G⁻¹ k l * ξ k * ξ l = ∑ a, ∑ b, η a * G a b * η b := by
    rw [hquad, hGη]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hη]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hrow : ∀ a, ξ a ^ 2 ≤ (d : ℝ) * C ^ 2 * ∑ b, η b ^ 2 := by
    intro a
    rw [hξa a]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h0 : 0 ≤ ∑ b, η b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ h0
    calc ∑ b, G a b ^ 2 ≤ ∑ _b : Fin d, C ^ 2 := Finset.sum_le_sum fun b _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hent a b) 2
      _ = d * C ^ 2 := by simp
  have h0 : 0 ≤ ∑ b, η b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hsum : ∑ k, ξ k ^ 2 ≤ ((d : ℝ) ^ 2 * C ^ 2 + 1) * ∑ b, η b ^ 2 := by
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hrow a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith
  have hD : 0 < (d : ℝ) ^ 2 * C ^ 2 + 1 := by positivity
  have hηlow := hlow η
  rw [hQ, div_mul_eq_mul_div, div_le_iff₀ hD]
  nlinarith [mul_le_mul_of_nonneg_left hsum hμ.le, mul_le_mul_of_nonneg_left hηlow hD.le]

/-- The quadratic form is homogeneous of degree two. -/
theorem ccpe_quad_scale {d : ℕ} (A : Fin d → Fin d → ℝ) (t : ℝ) (η : Fin d → ℝ) :
    ∑ a, ∑ b, (t • η) a * A a b * (t • η) b = t ^ 2 * ∑ a, ∑ b, η a * A a b * η b := by
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A lower bound of a quadratic form on the unit sphere `∑ η² = 1` holds as `m |η|²`. -/
theorem ccpe_quad_lower_of_sphere {d : ℕ} (A : Fin d → Fin d → ℝ) {m : ℝ}
    (h : ∀ η : Fin d → ℝ, ∑ k, η k ^ 2 = 1 → m ≤ ∑ a, ∑ b, η a * A a b * η b)
    (η : Fin d → ℝ) : m * ∑ k, η k ^ 2 ≤ ∑ a, ∑ b, η a * A a b * η b := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ k, η k ^ 2 := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases hs0.eq_or_lt with h0 | hpos
  · have hz : ∀ k, η k = 0 := fun k => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (η i))).1
        (hs ▸ h0.symm) k (Finset.mem_univ k)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    rw [← h0]
    simp [hz]
  · obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt s := ⟨_, rfl⟩
    have htp : 0 < t := ht ▸ Real.sqrt_pos.2 hpos
    have ht2 : t ^ 2 = s := by rw [ht, Real.sq_sqrt hs0]
    have hunit : ∑ k, (t⁻¹ • η) k ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, ← hs, ← ht2]
      field_simp
    have h1 := h _ hunit
    have heq : η = t • (t⁻¹ • η) := by rw [smul_smul, mul_inv_cancel₀ htp.ne', one_smul]
    have hQ : ∑ a, ∑ b, η a * A a b * η b =
        t ^ 2 * ∑ a, ∑ b, (t⁻¹ • η) a * A a b * (t⁻¹ • η) b := by
      conv_lhs => rw [heq]
      exact ccpe_quad_scale A t _
    rw [hQ, ht2, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 hpos.le

/-- An entrywise `ε`-perturbation changes the quadratic form by at most `ε d |η|²`. -/
theorem ccpe_quad_perturb {d : ℕ} (A B : Fin d → Fin d → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a b, |A a b - B a b| ≤ ε) (η : Fin d → ℝ) :
    ∑ a, ∑ b, η a * B a b * η b - ε * d * ∑ k, η k ^ 2 ≤ ∑ a, ∑ b, η a * A a b * η b := by
  have hsplit : ∑ a, ∑ b, η a * A a b * η b =
      ∑ a, ∑ b, η a * B a b * η b + ∑ a, ∑ b, η a * (A a b - B a b) * η b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hE : |∑ a, ∑ b, η a * (A a b - B a b) * η b| ≤ ε * (∑ a, |η a|) ^ 2 := by
    calc |∑ a, ∑ b, η a * (A a b - B a b) * η b|
        ≤ ∑ a, |∑ b, η a * (A a b - B a b) * η b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, |η a * (A a b - B a b) * η b| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, ε * (|η a| * |η b|) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          have := h a b
          have h0 : 0 ≤ |η a| * |η b| := by positivity
          nlinarith [abs_nonneg (η a), abs_nonneg (η b)]
      _ = ε * (∑ a, |η a|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  have hC : (∑ a, |η a|) ^ 2 ≤ (d : ℝ) * ∑ k, η k ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => |η i|)
    simpa [sq_abs] using h1
  have hlow := (abs_le.mp hE).1
  have h2 := mul_le_mul_of_nonneg_left hC hε
  rw [hsplit]
  nlinarith

/-- The unit sphere `∑ η² = 1` of `Fin d → ℝ` is compact. -/
theorem ccpe_isCompact_sphere (d : ℕ) :
    IsCompact {η : Fin d → ℝ | ∑ k, η k ^ 2 = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2)
      continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).2 ⟨1, fun η hη => ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  have hη' : ∑ k, η k ^ 2 = 1 := hη
  rw [← hη']
  exact Finset.single_le_sum (f := fun k => η k ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ k)

/-! ## The ellipticity -/

/-- **Child (a2-iii-4), proved.** See the module docstring. -/
theorem centredChartCoordElliptic : CentredChartCoordEllipticStatement.{u} E := by
  intro _ Y Z htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin ch hch K hK hKU
  classical
  -- the points `(s, x₁, v, w)` lie in the chart region over `ℛ*`
  have hreg : ∀ x ∈ K, ∀ v w : EuclideanSpace ℝ (Fin c.dim),
      ((x.2, x.1, v, w) : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim)) ∈
        lrstChartRegion c ch (limitRowStar Z φ R C M (-1) hI hIn hcompat) := by
    intro x hx v w
    have hx' := hKU hx
    have hIcc : x.2 ∈ Icc a b := Ioo_subset_Icc_self hx'.2
    refine ⟨hsub hIcc, hx'.1, fun h => ?_⟩
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (ch.symm x.1, ⟨x.2, h⟩)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub hIcc)))) (hwin hIcc)
  -- the limit Gram entries
  let Ginf : EuclideanSpace ℝ (Fin c.dim) × ℝ → Fin c.dim → Fin c.dim → ℝ := fun x k l =>
    lrstChartMetricCoord c ch (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
  have hGc : ∀ k l, ContinuousOn (fun x => Ginf x k l) K := by
    intro k l x hx
    have hx' := hKU hx
    have hca := lrgt_contDiffAt_chartMetricCoord c hch
      (x := (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)))
      (hsub (Ioo_subset_Icc_self hx'.2)) hx'.1
    let fk : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ))
    have hf : Continuous fk := by fun_prop
    exact (ContinuousAt.comp (f := fk) hca.continuousAt hf.continuousAt).continuousWithinAt
  obtain ⟨C0, hC0⟩ : ∃ C0, ∀ x ∈ K, ∀ k l, |Ginf x k l| ≤ C0 := by
    have hc : ContinuousOn (fun x => Ginf x) K :=
      continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => hGc k l
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨C0, fun x hx k l => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (Ginf x k) l).trans ((norm_le_pi_norm (Ginf x) k).trans (hC0 x hx))
  -- the positive lower bound of the limit quadratic form on `K`
  set S : Set (Fin c.dim → ℝ) := {η | ∑ k, η k ^ 2 = 1} with hSdef
  have hcont : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin c.dim) × ℝ) × (Fin c.dim → ℝ) =>
      ∑ k, ∑ l, p.2 k * Ginf p.1 k l * p.2 l) (K ×ˢ S) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
    refine (((continuous_apply k).comp continuous_snd).continuousOn.mul ?_).mul
      ((continuous_apply l).comp continuous_snd).continuousOn
    exact (hGc k l).comp continuousOn_fst fun p hp => hp.1
  have hposK : ∀ p ∈ K ×ˢ S, (0 : ℝ) < ∑ k, ∑ l, p.2 k * Ginf p.1 k l * p.2 l := by
    rintro ⟨x, η⟩ ⟨hx, hη⟩
    have hxt : x.1 ∈ ch.target := (hKU hx).1
    have hinj : Function.Injective (mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1) :=
      (mdifferentiable_of_mem_atlas (I := 𝓡 c.dim) hch).symm.mfderiv_injective
        (by simpa using hxt)
    have hq := lrgcsp_gram_quad ((c.metric x.2).inner (ch.symm x.1))
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1) (fun k => EuclideanSpace.single k (1 : ℝ)) η
    have hv : (∑ k, η k • EuclideanSpace.single k (1 : ℝ)) ≠ 0 := by
      intro h0
      have hz : ∀ k, η k = 0 := Fintype.linearIndependent_iff.1
        (EuclideanSpace.basisFun (Fin c.dim) ℝ).toBasis.linearIndependent η
        (by simpa [EuclideanSpace.basisFun_apply] using h0)
      have hη' : ∑ k, η k ^ 2 = 1 := hη
      simp [hz] at hη'
    have hLv : mfderiv (𝓡 c.dim) (𝓡 c.dim) ch.symm x.1
        (∑ k, η k • EuclideanSpace.single k (1 : ℝ)) ≠ 0 := fun h0 =>
      hv (hinj (h0.trans (map_zero _).symm))
    have hpos := (c.metric x.2).pos (ch.symm x.1) _ hLv
    simp only [Ginf, lrstChartMetricCoord]
    rw [hq]
    exact hpos
  obtain ⟨m, hm, hmle⟩ := ((hK.prod (ccpe_isCompact_sphere c.dim))).exists_forall_le' hcont hposK
  have hlowinf : ∀ x ∈ K, ∀ η : Fin c.dim → ℝ,
      m * ∑ k, η k ^ 2 ≤ ∑ k, ∑ l, η k * Ginf x k l * η l := fun x hx η =>
    ccpe_quad_lower_of_sphere (Ginf x) (fun η hη => hmle (x, η) ⟨hx, hη⟩) η
  -- uniform closeness of the entries
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = m / (2 * ((c.dim : ℝ) + 1)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεd : ε * c.dim ≤ m / 2 := by
    rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hclose : ∀ᶠ i in atTop, ∀ k l, ∀ x ∈ K,
      |ccpMetric Z φ Dg.map c ch i x k l - Ginf x k l| ≤ ε := by
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    let f : EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) :=
      fun x => (x.2, x.1, EuclideanSpace.single k 1, EuclideanSpace.single l 1)
    have hf : Continuous f := by fun_prop
    obtain ⟨k0, hk0⟩ := Dg.joint_metric c ch hch (f '' K) (hK.image hf)
      (by rintro _ ⟨x, hx, rfl⟩; exact hreg x hx _ _) 0 ε hε
    refine eventually_atTop.2 ⟨k0, fun i hi x hx => ?_⟩
    have h0 := hk0 i hi 0 le_rfl (f x) (mem_image_of_mem f hx)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0
  refine ⟨m / 2 / ((c.dim : ℝ) ^ 2 * (|C0| + ε) ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [hclose] with i hi x hx ξ
  have hlowi : ∀ η : Fin c.dim → ℝ, m / 2 * ∑ k, η k ^ 2 ≤
      ∑ k, ∑ l, η k * ccpMetric Z φ Dg.map c ch i x k l * η l := by
    intro η
    have h1 := ccpe_quad_perturb (ccpMetric Z φ Dg.map c ch i x) (Ginf x) hε.le
      (fun k l => hi k l x hx) η
    have h2 := hlowinf x hx η
    have h4 : 0 ≤ ∑ k, η k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hεd h4]
  have hent : ∀ k l, |ccpMetric Z φ Dg.map c ch i x k l| ≤ |C0| + ε := by
    intro k l
    have h1 := hi k l x hx
    have h2 := hC0 x hx k l
    have h3 := abs_sub_abs_le_abs_sub (ccpMetric Z φ Dg.map c ch i x k l) (Ginf x k l)
    linarith [le_abs_self C0]
  exact ccpe_inv_quad_lower (ccpMetric Z φ Dg.map c ch i x) (by positivity) hlowi hent ξ

end RicciFlow.Bamler.Structure
