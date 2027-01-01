/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParallelLevelTubeRetractionChildren
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceGradientFlowProof
import DifferentialGeometry.Topology.Diffeomorph.Flow

/-! # The retraction of the parallel level tube, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
(the normal exponential map `Σ⁰∞ × B²_ρ → ℛ_{-1/2}`).

`parallelLevelTubeFlowBox` proves the child `ParallelLevelTubeFlowBoxStatement`
(`ParallelLevelTubeRetractionChildren.lean`), and `parallelLevelTubeRetraction` the frozen
`ParallelLevelTubeRetractionStatement` (`ParallelLevelTubeChildren.lean`) through
`parallelLevelTubeRetraction_of_flowBox`, with no remaining child.

The flow box. On `M × ℝᵏ` the field `Y(q, u) = (Σ u_a ∇f_a(q), 0)` is cut off by
`χ₁(q) χ₂(u)`: `χ₁` smooth, `[0, 1]`-valued, equal to `1` on the compact `closure B(x, ρ)` and
supported in a compact `K'`; `χ₂` a bump equal to `1` on `closedBall(0, ρ/2)`. The cut-off field
has compact support, hence a smooth global flow (`Diffeomorph.compactSupportFlow`); put
`Φ(p, s) = pr₁ Flow₁(p, s)`. Along `c_s(t) = pr₁ Flow_t(p, s)` the second component stays `s`,
the speed is `≤ |s|`, so `c_s(t) ∈ B(x, ρ)` for `|t| |s| < ρ/2` and `c_s` is an integral curve
of `Z_s = Σ s_a ∇f_a` there. Uniqueness of integral curves (`comp_mul`) gives
`Φ(p, τ s) = c_s(τ)`, the radial equation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Operator (gradientFun gradientFun_contMDiffAt)
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

open ParallelLevelTubeRetraction in
/-- **The flow box of parallel orthonormal gradients**, proved. -/
theorem parallelLevelTubeFlowBox : ParallelLevelTubeFlowBoxStatement.{u} := by
  intro d k M _ _ _ _ _ g f hsm hON x ρ hρ hK
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) M
  -- the cutoff `χ₁` on `M`
  obtain ⟨K', hK'c, hKK'⟩ := exists_compact_superset hK
  obtain ⟨χ₁, hχ₁0, hχ₁1, hχ₁01⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 d) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hKK')
  -- the cutoff `χ₂` on `ℝᵏ`
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin k)) := ⟨ρ / 2, ρ, half_pos hρ, by linarith⟩
  -- the field `Y(q, u) = (Σ u_a ∇f_a(q), 0)`
  have hXs : ∀ a, ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun q => (⟨q, gradientFun g (f a) q⟩ : TangentBundle (𝓡 d) M)) :=
    fun a q => gradientFun_contMDiffAt g ((hsm a).contMDiffAt)
  let L : Fin k → (z : M × EuclideanSpace ℝ (Fin k)) →
      TangentSpace ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) z :=
    fun a z => (gradientFun g (f a) z.1, (0 : EuclideanSpace ℝ (Fin k)))
  have hL : ∀ a, ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))).tangent ∞
      (fun z => (⟨z, L a z⟩ : TangentBundle ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (M × EuclideanSpace ℝ (Fin k)))) := fun a =>
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡 d) (M := M)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (M' := EuclideanSpace ℝ (Fin k)) (n := ∞)).comp
      (((hXs a).comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) :
          EuclideanSpace ℝ (Fin k) → Type _)).comp
          contMDiff_snd))
  let Y : (z : M × EuclideanSpace ℝ (Fin k)) →
      TangentSpace ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) z :=
    fun z => ∑ a, z.2 a • L a z
  have hY : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))).tangent ∞
      (fun z => (⟨z, Y z⟩ : TangentBundle ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (M × EuclideanSpace ℝ (Fin k)))) :=
    ContMDiff.sum_section (t := fun a z => z.2 a • L a z) (fun a _ =>
      ContMDiff.smul_section (f := fun z : M × EuclideanSpace ℝ (Fin k) => z.2 a)
        (((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff).comp
          contMDiff_snd) (hL a))
  have hY1 : ∀ w : M × EuclideanSpace ℝ (Fin k),
      (Y w).1 = ∑ a, w.2 a • gradientFun g (f a) w.1 := by
    intro w
    change (∑ a, w.2 a • ((gradientFun g (f a) w.1, (0 : EuclideanSpace ℝ (Fin k))) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))).1 = _
    rw [Prod.fst_sum]
    rfl
  have hY2 : ∀ w : M × EuclideanSpace ℝ (Fin k), (Y w).2 = 0 := by
    intro w
    change (∑ a, w.2 a • ((gradientFun g (f a) w.1, (0 : EuclideanSpace ℝ (Fin k))) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))).2 = _
    rw [Prod.snd_sum]
    simp
  -- the cut-off field
  let r : M × EuclideanSpace ℝ (Fin k) → ℝ := fun z => χ₁ z.1 * b z.2
  have hr : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, ℝ) ∞ r :=
    (χ₁.contMDiff.comp contMDiff_fst).mul (b.contDiff.contMDiff.comp contMDiff_snd)
  let V : (z : M × EuclideanSpace ℝ (Fin k)) →
      TangentSpace ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) z := fun z => r z • Y z
  have hV : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))) ∞
      (fun z => (⟨z, V z⟩ : TangentBundle ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (M × EuclideanSpace ℝ (Fin k)))) :=
    ContMDiff.smul_section hr hY
  have hsupp : IsCompact (tsupport V) := by
    refine (hK'c.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_
        (hK'c.isClosed.prod Metric.isClosed_closedBall))
    intro z hz
    have hr0 : r z ≠ 0 := fun h => hz (by
      change r z • Y z = 0
      rw [h, zero_smul])
    have h1 : χ₁ z.1 ≠ 0 := left_ne_zero_of_mul hr0
    have h2 : b z.2 ≠ 0 := right_ne_zero_of_mul hr0
    refine ⟨?_, ?_⟩
    · by_contra hn
      exact h1 (hχ₁0 (fun hi => hn (interior_subset hi)))
    · have : z.2 ∈ Function.support b := h2
      rw [b.support_eq] at this
      exact Metric.ball_subset_closedBall this
  -- the global flow of the cut-off field
  let Fl := Diffeomorph.compactSupportFlow V hV hsupp
  have hFlc : ∀ z, IsMIntegralCurve (fun t => Fl t z) V := fun z =>
    Diffeomorph.isMIntegralCurve_compactSupportFlow V hV hsupp z
  have hFls : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) ∞
      (fun q : ℝ × (M × EuclideanSpace ℝ (Fin k)) => Fl q.1 q.2) :=
    Diffeomorph.contMDiff_compactSupportFlow V hV hsupp
  have hFl0 : ∀ z, Fl 0 z = z := fun z => by
    simp only [Fl, Diffeomorph.compactSupportFlow_zero, Diffeomorph.coe_refl, id_eq]
  have hVsnd : ∀ w, (V w).2 = 0 := fun w => by
    change (r w • ∑ a, w.2 a • ((gradientFun g (f a) w.1, (0 : EuclideanSpace ℝ (Fin k))) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))).2 = 0
    rw [Prod.smul_snd, Prod.snd_sum]
    simp
  have hVfst : ∀ w, (V w).1 = r w • ∑ a, w.2 a • gradientFun g (f a) w.1 := fun w => by
    change (r w • ∑ a, w.2 a • ((gradientFun g (f a) w.1, (0 : EuclideanSpace ℝ (Fin k))) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k))).1 = _
    rw [Prod.smul_fst, Prod.fst_sum]
    rfl
  -- the second component is constant
  have hsnd : ∀ z t, (Fl t z).2 = z.2 := by
    intro z
    have hd : ∀ t, HasDerivAt (fun t => (Fl t z).2) 0 t := by
      intro t
      have h := ((hasMFDerivAt_snd (I := 𝓡 d) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (Fl t z)).comp t (hFlc z t)).hasFDerivAt
      refine h.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      change (1 : ℝ) • (V (Fl t z)).2 = (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin k))
      rw [hVsnd]
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
      t 0
    rw [this, hFl0]
  -- the first component
  have hfst : ∀ z t, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun t => (Fl t z).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (r (Fl t z) • ∑ a, z.2 a • gradientFun g (f a) (Fl t z).1)) := by
    intro z t
    have h := (hasMFDerivAt_fst (I := 𝓡 d) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (Fl t z)).comp t (hFlc z t)
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    rw [← hsnd z t, ← hVfst]
    rfl
  have hr01 : ∀ w, 0 ≤ r w ∧ r w ≤ 1 := fun w =>
    ⟨mul_nonneg (hχ₁01 w.1).1 (b.nonneg' w.2),
      by nlinarith [(hχ₁01 w.1).1, (hχ₁01 w.1).2, b.nonneg' w.2, b.le_one (x := w.2)]⟩
  have hb1 : ∀ s : EuclideanSpace ℝ (Fin k), ‖s‖ < ρ / 2 → b s = 1 := fun s hs =>
    b.one_of_mem_closedBall (show s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (ρ / 2)
      by rw [mem_closedBall_zero_iff]; exact hs.le)
  have hin : ∀ (q : M) (c : ℝ) (s : EuclideanSpace ℝ (Fin k)),
      g.inner q (c • ∑ a, s a • gradientFun g (f a) q) (c • ∑ a, s a • gradientFun g (f a) q) =
        (c * ‖s‖) ^ 2 := by
    intro q c s
    have h := inner_comb_comb g hON q s
    rw [← norm_sq_eq_sum] at h
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h]
    ring
  -- the speed bound: `d(p, c_s(t)) ≤ |t| |s|`
  have hdist : ∀ (p : M) (s : EuclideanSpace ℝ (Fin k)) (t : ℝ),
      riemannianEDistOf g p (Fl t (p, s)).1 ≤ ENNReal.ofReal (|t| * ‖s‖) := by
    intro p s t
    have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (fun t : ℝ => (Fl t (p, s)).1) :=
      contMDiff_fst.comp (hFls.comp (contMDiff_id.prodMk contMDiff_const))
    have hspeed : ∀ t', Real.sqrt (g.inner (Fl t' (p, s)).1
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => (Fl t (p, s)).1) t' 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => (Fl t (p, s)).1) t' 1)) ≤ ‖s‖ := by
      intro t'
      rw [(hfst (p, s) t').mfderiv]
      change Real.sqrt (g.inner (Fl t' (p, s)).1
        ((1 : ℝ) • (r (Fl t' (p, s)) • ∑ a, s a • gradientFun g (f a) (Fl t' (p, s)).1))
        ((1 : ℝ) • (r (Fl t' (p, s)) • ∑ a, s a • gradientFun g (f a) (Fl t' (p, s)).1))) ≤ ‖s‖
      rw [one_smul, hin, Real.sqrt_sq_eq_abs]
      obtain ⟨h0, h1'⟩ := hr01 (Fl t' (p, s))
      rw [abs_of_nonneg (mul_nonneg h0 (norm_nonneg s))]
      nlinarith [norm_nonneg s]
    have hγ1 := hγs.contMDiffOn (s := univ) |>.of_le (m := 1) (by simp)
    rcases le_total 0 t with ht | ht
    · have h := GradientFlowBall.riemannianEDistOf_le_of_speed_le g ht (hγ1.mono (subset_univ _))
        (C := ‖s‖) (fun t' _ => hspeed t')
      simp only [hFl0] at h
      refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [abs_of_nonneg ht]
      ring
    · have h := GradientFlowBall.riemannianEDistOf_le_of_speed_le g ht (hγ1.mono (subset_univ _))
        (C := ‖s‖) (fun t' _ => hspeed t')
      simp only [hFl0] at h
      rw [riemannianEDistOf_comm]
      refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [abs_of_nonpos ht]
      ring
  -- `c_s` is an integral curve of `Z_s` while `|t| |s| < ρ/2`
  have hcurve : ∀ p ∈ riemannianBallOf g x (ρ / 2), ∀ s : EuclideanSpace ℝ (Fin k),
      ‖s‖ < ρ / 2 → ∀ t : ℝ, |t| * ‖s‖ < ρ / 2 →
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun t => (Fl t (p, s)).1) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, s a • gradientFun g (f a) (Fl t (p, s)).1)) := by
    intro p hp s hs t ht
    have hball : (Fl t (p, s)).1 ∈ closure (riemannianBallOf g x ρ) := by
      refine subset_closure ?_
      change riemannianEDistOf g x (Fl t (p, s)).1 < ENNReal.ofReal ρ
      calc riemannianEDistOf g x (Fl t (p, s)).1
          ≤ riemannianEDistOf g x p + riemannianEDistOf g p (Fl t (p, s)).1 :=
            riemannianEDistOf_triangle g _ _ _
        _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) :=
            ENNReal.add_lt_add hp ((hdist p s t).trans_lt
              ((ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).2 ht))
        _ = ENNReal.ofReal ρ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    have hs2 : (Fl t (p, s)).2 = s := hsnd (p, s) t
    have hr1 : r (Fl t (p, s)) = 1 := by
      change χ₁ (Fl t (p, s)).1 * b (Fl t (p, s)).2 = 1
      rw [hχ₁1 hball, Pi.one_apply, hs2, hb1 s hs, mul_one]
    have h := hfst (p, s) t
    rw [hr1, one_smul] at h
    exact h
  -- the parameter fields
  let Zf : EuclideanSpace ℝ (Fin k) → (q : M) → TangentSpace (𝓡 d) q :=
    fun s q => ∑ a, s a • gradientFun g (f a) q
  have hZ1 : ∀ s, ContMDiff (𝓡 d) (𝓡 d).tangent 1
      (fun q => (⟨q, Zf s q⟩ : TangentBundle (𝓡 d) M)) := fun s =>
    (ContMDiff.sum_section (t := fun a q => s a • gradientFun g (f a) q)
      (fun a _ => (hXs a).const_smul_section (a := s a))).of_le (by simp)
  have hT : ∀ s : EuclideanSpace ℝ (Fin k), ‖s‖ < ρ / 2 → ∃ T : ℝ, 1 < T ∧
      ∀ τ ∈ Ioo (-T) T, |τ| * ‖s‖ < ρ / 2 := by
    intro s hs
    have hsn := norm_nonneg s
    refine ⟨(3 * ρ / 4) / (‖s‖ + ρ / 4), ?_, fun τ hτ => ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · have hτ' : |τ| < (3 * ρ / 4) / (‖s‖ + ρ / 4) := abs_lt.2 hτ
      have hT2 : (3 * ρ / 4) / (‖s‖ + ρ / 4) * ‖s‖ < ρ / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_lt_mul_of_pos_left hs hρ]
      exact (mul_le_mul_of_nonneg_right hτ'.le hsn).trans_lt hT2
  refine ⟨fun p s => (Fl 1 (p, s)).1,
    contMDiff_fst.comp (hFls.comp (contMDiff_const.prodMk contMDiff_id)), fun p => ?_, ?_⟩
  · have hY0 : Y (p, 0) = 0 := by simp [Y]
    have hV0 : V (p, 0) = 0 := by
      change r (p, 0) • Y (p, 0) = 0
      rw [hY0, smul_zero]
    change (Fl 1 (p, 0)).1 = p
    rw [show Fl 1 (p, 0) = (p, 0) from
      Diffeomorph.compactSupportFlow_apply_eq_self_of_eq_zero V hV hsupp hV0 1]
  intro p hp s hs τ hτ
  have hs' : ‖s‖ < ρ / 2 := mem_ball_zero_iff.1 hs
  -- `Φ(p, τ' s) = c_s(τ')` for `|τ'| |s| < ρ/2`
  have hresc : ∀ τ' : ℝ, |τ'| * ‖s‖ < ρ / 2 → (Fl 1 (p, τ' • s)).1 = (Fl τ' (p, s)).1 := by
    intro τ' hτ'
    have hun : ‖τ' • s‖ = |τ'| * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hu : ‖τ' • s‖ < ρ / 2 := by rw [hun]; exact hτ'
    obtain ⟨T, hT1, hTs⟩ := hT (τ' • s) hu
    have h₁ : IsMIntegralCurveOn (fun t => (Fl t (p, τ' • s)).1) (Zf (τ' • s)) (Ioo (-T) T) :=
      fun t ht => (hcurve p hp (τ' • s) hu t (hTs t ht)).hasMFDerivWithinAt
    have h₂0 : IsMIntegralCurveOn (fun t => (Fl t (p, s)).1) (Zf s)
        {t | |t| * ‖s‖ < ρ / 2} :=
      fun t ht => (hcurve p hp s hs' t ht).hasMFDerivWithinAt
    have h₂ := (h₂0.comp_mul τ').mono (s' := Ioo (-T) T) (by
      intro t ht
      change |t * τ'| * ‖s‖ < ρ / 2
      rw [abs_mul, mul_assoc, ← hun]
      exact hTs t ht)
    have hfield : τ' • Zf s = Zf (τ' • s) := funext fun q => by
      simp [Zf, Finset.smul_sum, smul_smul]
    rw [hfield] at h₂
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith, by linarith⟩ (hZ1 (τ' • s)) h₁ h₂ (by simp [hFl0])
    simpa using heq ⟨by linarith, hT1⟩
  have hO : IsOpen {τ' : ℝ | |τ'| * ‖s‖ < ρ / 2} :=
    isOpen_lt (continuous_abs.mul continuous_const) continuous_const
  have hev : (fun τ' : ℝ => (Fl 1 (p, τ' • s)).1) =ᶠ[𝓝 τ] fun τ' => (Fl τ' (p, s)).1 := by
    filter_upwards [hO.mem_nhds hτ] with τ' hτ'
    exact hresc τ' hτ'
  change HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun τ' : ℝ => (Fl 1 (p, τ' • s)).1) τ
    ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, s a • gradientFun g (f a) (Fl 1 (p, τ • s)).1))
  rw [hresc τ hτ]
  exact (hcurve p hp s hs' τ hτ).congr_of_eventuallyEq_abuse hev

/-- **Child 7a-3(ii-a-2), proved: the `1`-Lipschitz retraction of the parallel level tube.** -/
theorem parallelLevelTubeRetraction : ParallelLevelTubeRetractionStatement.{u} :=
  parallelLevelTubeRetraction_of_flowBox parallelLevelTubeFlowBox

end RicciFlow.Bamler.Structure
