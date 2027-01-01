/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BufferedCenteredCompactLink
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedPhysicalDistances
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedParabolicBound

/-! # Physical translated charts of an actual compact-level limit -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage
open SphericalEnd BryantLaw SteadyTranslation
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "I₃" => 𝓡 3
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) I₃
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {H : SmoothCylindricalModel g f} {x : ℕ → M} {d : ℕ → ℝ} {hd : ∀ n, 0 < d n}
    {o : RoundLink} (L : BufferedCompactLevelLimit H x d hd o)

/-- A single axial marking of all translated physical stages. The spatial metric
converges in quadratic form on every compact product band. Uniform curvature constants
through the common time buffer are independent of the chosen band's length. -/
theorem BufferedCompactLevelLimit.exists_translated_tube (hz : Tendsto d atTop (𝓝 0)) :
    letI := H.connected
    let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
    let G := canonicalMetricFamily g (-f) 0 H.complete H.steady
    let m := (euclideanMetric (E := ℝ)).prod L.limitMetric
    let σ := L.index
    let gₙ := fun n t => scaleMetric (d (σ n)^2) (sq_pos_of_pos (hd (σ n)))
      (G (t / d (σ n)^2))
    ∃ a > (0 : ℝ), ∃ φ : ℕ → PartialDiffeomorph J I₄ (ℝ × RoundLink) M ∞,
      (∀ n, (φ n).source = univ) ∧ (∀ n, φ n (0, o) = x (σ n)) ∧
      (∀ n (q : ℝ × RoundLink), φ n q = Φ (q.1 / (a * d (σ n))) (L.map n q.2)) ∧
      (∀ K : Set (ℝ × RoundLink), IsCompact K → ∀ A : ℝ, 1 < A → ∀ᶠ n in atTop,
        ∀ q ∈ K, ∀ v : TangentSpace J q,
          let W := mfderiv J I₄ (φ n) q v
          m.inner q v v ≤ A^2*(gₙ n 0).inner (φ n q) W W ∧
            (gₙ n 0).inner (φ n q) W W ≤ A^2*m.inner q v v) ∧
      ∃ δ > (0 : ℝ), ∃ C : ℕ → ℝ, ∀ j, ∀ K : Set (ℝ × RoundLink), IsCompact K →
        ∀ᶠ n in atTop, ∀ q ∈ K, ∀ t : ℝ, |t| ≤ δ → curvDerivNorm j (gₙ n t) (φ n q) ≤ C j := by
  let := H.connected
  intro Φ G m σ gₙ
  obtain ⟨E,hE,hEn⟩ := H.exists_positive_hamiltonEnergy
  let a := Real.sqrt E
  have ha : 0 < a := Real.sqrt_pos.mpr hE
  let i := L.map
  have hgen (y : M) : gradFun g (⇑(-f)) y = -gradFun g f y :=
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) y)
  have henergy (y : M) : metricScalarAt g y + g.inner y (gradFun g (⇑(-f)) y)
      (gradFun g (⇑(-f)) y) = a^2 := by
    simpa only [hgen,map_neg,neg_apply,neg_neg,a,Real.sq_sqrt hE.le,hamiltonEnergy,
      normGradSqFun] using hEn y
  have hlevel n z : (-f) (i n z) = -(f (x (σ n))) := congrArg Neg.neg (L.level n z)
  have hreg n z : gradFun g (⇑(-f)) (i n z) ≠ 0 := by
    rw [hgen, neg_ne_zero]
    exact L.regular n z
  obtain ⟨δ,hδ,C,hcurv⟩ := L.curvature
  have hcenter (j : ℕ) : ∀ᶠ n in atTop, ∀ t ∈ Icc (-δ) δ, ∀ z,
      curvDerivNorm j (gₙ n t) (i n z) ≤ C j := by
    filter_upwards [hcurv j] with n hn
    intro t ht z
    apply hn z _ _ t (abs_le.mpr ht)
    change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hlink (A : ℝ) (hA : 1 < A) : ∀ᶠ n in atTop, ∀ z, ∀ v : TangentSpace I₃ z,
      let W := mfderiv I₃ I₄ (i n) z v
      L.limitMetric.inner z v v ≤ A * (d (σ n)^2 * g.inner (i n z) W W) ∧
        d (σ n)^2 * g.inner (i n z) W W ≤ A * L.limitMetric.inner z v v := by
    let ε := min (A - 1) (1 - 1/A)
    have hA₀ := zero_lt_one.trans hA
    have hε : 0 < ε := lt_min (sub_pos.mpr hA) (sub_pos.mpr ((div_lt_one hA₀).mpr hA))
    filter_upwards [L.convergence.eventually_quadratic_bounds isCompact_univ hε] with n hn
    intro z v
    have hq := hn z (mem_univ z) v
    simp only [SmoothRiemannianMetric.pullbackOfImmersion_inner, scaleMetric_inner] at hq
    let V := L.limitMetric.inner z v v
    have hV : 0 ≤ V := metric_inner_self_nonneg _ _ _
    have hlow : V/A ≤ (1-ε)*V := by
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_right _ hV
      have := min_le_right (A-1) (1-1/A)
      dsimp [ε]
      simpa only [one_div] using (show 1/A ≤ 1 - min (A-1) (1-1/A) by linarith)
    have hup : (1+ε)*V ≤ A*V :=
      mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [min_le_left (A-1) (1-1/A)]) hV
    exact ⟨(div_le_iff₀ hA₀).mp (hlow.trans hq.1) |>.trans_eq (mul_comm _ A),hq.2.trans hup⟩
  have hz₁ := hz.comp L.increasing.tendsto_atTop
  obtain ⟨φ,hsrc,heq,hquad⟩ := exists_calibrated_charts_of_compact_level g (-f) H.complete H.steady
    ha L.limitMetric (by simp) i (fun n => (L.embedding n).isImmersion.contMDiff)
    (fun n => (L.embedding n).isEmbedding.injective)
    (fun n => (L.embedding n).isImmersion.mfderiv_injective (by simp)) _ hlevel hreg
    (d ∘ σ) (fun n => hd _) hz₁ henergy hδ (C := max (C 0) 0) (le_max_right ..)
    ((hcenter 0).mono fun n hn t ht z => (hn t ht z).trans (le_max_left ..)) hlink
  refine ⟨a,ha,φ,hsrc,?_,heq,?_,δ/2,by positivity,C,?_⟩
  · intro n
    rw [heq]
    change Φ (0 / _) (i n o) = _
    rw [zero_div]
    change canonicalFlowDiffeomorph _ _ _ _ _ 0 _ = _
    rw [canonicalFlowDiffeomorph_zero]
    exact L.marked n
  · intro K hK A hA
    filter_upwards [hquad K hK A hA] with n hn
    simpa only [gₙ,G,zero_div,canonicalMetricFamily_zero,Function.comp_def,m] using hn.2
  · intro j K hK
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := Prod.fst) continuous_fst.continuousOn
    have ht := calibrated_translated_curvature_bound g (-f) H.complete H.steady i j ha (d ∘ σ)
      (fun n => hd _) hz₁ (a := -(δ/2)) (b := δ/2) (δ := δ/2) (C := C j) (by positivity)
      ((hcenter j).mono fun n hn t ht z => hn t ⟨by linarith [ht.1],by linarith [ht.2]⟩ z) R
    filter_upwards [ht] with n hn
    intro q hq t ht
    rw [heq]
    exact hn t (abs_le.mp ht) q.1 (hR q hq) q.2

end BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage
