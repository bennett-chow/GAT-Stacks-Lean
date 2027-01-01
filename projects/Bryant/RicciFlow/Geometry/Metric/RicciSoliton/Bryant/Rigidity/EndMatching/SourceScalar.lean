/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.AngularBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.TransformDecay

/-! # Cartesian scalar curvature jets from the normal-flow metric

Hamilton normalization identifies the radial Gram coefficient with the reciprocal
of the squared gradient speed. Inverting this coefficient near its limit one
recovers every scalar jet directly from the coordinate metric jets.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Polynomial growth of jets is independent of a function's extension over a compact core. -/
theorem PolynomialJetGrowth.congr {f g : E → F} (hf : PolynomialJetGrowth f)
    (h : f =ᶠ[comap (norm : E → ℝ) atTop] g) : PolynomialJetGrowth g := by
  intro n
  obtain ⟨m, hm⟩ := hf n
  have hjet := (Filter.eventually_all_finset (Finset.range (n + 1))).2
    (fun i _ => eventuallyEq_jet_of_eq_at_infty h i)
  refine ⟨m, ?_⟩
  filter_upwards [hm, hjet] with x hx he
  intro j hj
  rw [← he j (Finset.mem_range.mpr (by omega))]
  exact hx j hj

/-- Applying a polynomially bounded operator field to a polynomially bounded vector field
preserves the corresponding estimates for every fixed jet. -/
theorem PolynomialJetGrowth.clm_apply_on {U : Set E} (hU : IsOpen U)
    (hUt : U ∈ comap (norm : E → ℝ) atTop) {a : E → F →L[ℝ] G} {f : E → F}
    (ha : ContDiffOn ℝ ∞ a U) (hf : ContDiffOn ℝ ∞ f U)
    (hA : PolynomialJetGrowth a) (hF : PolynomialJetGrowth f) :
    PolynomialJetGrowth (fun x => a x (f x)) := by
  intro n
  obtain ⟨k, hk⟩ := hA n
  obtain ⟨l, hl⟩ := hF n
  refine ⟨k + l + 1, ?_⟩
  have hN : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  filter_upwards [hk, hl, hUt, hN.eventually (eventually_ge_atTop ((2 : ℝ) ^ n))]
    with x hax hfx hx hr
  intro j hj
  rw [← iteratedFDerivWithin_of_isOpen j hU hx]
  let B := ContinuousLinearMap.id ℝ (F →L[ℝ] G)
  apply (B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one ha hf hU.uniqueDiffOn hx
    (by simp : (j : ℕ∞ω) ≤ ∞) ContinuousLinearMap.norm_id_le).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖x‖ ^ k * ‖x‖ ^ l := by
      apply Finset.sum_le_sum
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (j - i) hU hx]
      gcongr
      · exact hax i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
      · exact hfx _ ((Nat.sub_le j i).trans hj)
    _ = (2 : ℝ) ^ j * ‖x‖ ^ k * ‖x‖ ^ l := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ ‖x‖ * ‖x‖ ^ k * ‖x‖ ^ l := by
      gcongr
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans hr
    _ = _ := by ring

/-- Composing an exterior field with a smooth function near its finite limit preserves
polynomial growth at all orders. The hypotheses allow singularities away from the limit. -/
theorem PolynomialJetGrowth.comp_at_limit {U : Set E} {V : Set F} (hU : IsOpen U)
    (hV : IsOpen V) (hUt : U ∈ comap (norm : E → ℝ) atTop) {f : E → F} {g : F → G}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    {p : F} (hp : p ∈ V) (hlim : Tendsto f (comap (norm : E → ℝ) atTop) (𝓝 p))
    (hF : PolynomialJetGrowth f) : PolynomialJetGrowth (g ∘ f) := by
  let W := U ∩ f ⁻¹' V
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hco := (hf.continuousOn x hx.1).continuousAt (hU.mem_nhds hx.1)
    exact inter_mem (hU.mem_nhds hx.1) (hco (hV.mem_nhds hx.2))
  have hWt : W ∈ comap (norm : E → ℝ) atTop := inter_mem hUt (hlim (hV.mem_nhds hp))
  apply hF.comp_of_bounds hW hV hWt (hf.mono inter_subset_left) hg (fun _ hx => hx.2)
  intro n
  have hN : Tendsto (norm : E → ℝ) (comap norm atTop) atTop := tendsto_comap
  have hi (j : ℕ) :
      ∀ᶠ x in comap (norm : E → ℝ) atTop, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ ‖x‖ := by
    have hL := (((hg.contDiffAt (hV.mem_nhds hp)).continuousAt_iteratedFDeriv
      (by simp : (j : ℕ∞ω) ≤ ∞)).norm.tendsto).comp hlim
    let b := ‖iteratedFDeriv ℝ j g p‖ + 1
    filter_upwards [hL.eventually (gt_mem_nhds (by dsimp [b]; linarith :
      ‖iteratedFDeriv ℝ j g p‖ < b)), hN.eventually (eventually_ge_atTop b)] with x hx hy
    exact hx.le.trans hy
  refine ⟨1, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range (n + 1))).2 (fun j _ => hi j)]
    with x hx
  exact fun j hj => (hx j (Finset.mem_range.mpr (by omega))).trans_eq (pow_one _).symm

namespace NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The squared speed of a unit Cartesian radial vector for the actual normal-flow metric. -/
def radialGram (x : Euc 4) : ℝ := C.gram x (radialDirection x) (radialDirection x)

omit [T2Space M] in
theorem radialGram_eq {x : Euc 4} (hx : x ∈ C.chart.source) :
    C.radialGram x = (1 - metricScalarAt g (C.chart x))⁻¹ := by
  have hn := norm_radialDirection (C.start_pos.trans ((C.source_iff x).mp hx))
  have he := C.radial_inner hx (radialDirection x)
  change C.radialGram x = _ * ⟪radialDirection x, radialDirection x⟫_ℝ at he
  simpa only [real_inner_self_eq_norm_sq, hn, one_pow, mul_one] using he

/-- Polynomial jets of radial unit directions on the Cartesian exterior. -/
theorem polynomialJetGrowth_radialDirection : PolynomialJetGrowth radialDirection := by
  let U := {x : Euc 4 | 0 < ‖x‖}
  have hs : ContDiffOn ℝ ∞ (fun x : Euc 4 => ‖x‖⁻¹) U := by
    intro x hx
    exact ((contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hx)).inv (ne_of_gt hx)).contDiffWithinAt
  have hp : PolynomialJetGrowth (fun x : Euc 4 => ‖x‖⁻¹) := by
    apply polynomialJetGrowth_radial (a := 0) (σ := fun t => t⁻¹)
      (contDiffOn_id.inv (fun t (ht : 0 < t) => ht.ne'))
    simpa only [Real.rpow_neg_one] using polynomialDerivativesAtTop_rpow (-1)
  exact PolynomialJetGrowth.smul_on (isOpen_lt continuous_const continuous_norm)
    (tendsto_comap.eventually (eventually_gt_atTop 0)) hs contDiffOn_id hp
    (polynomialJetGrowth_of_temperate Function.HasTemperateGrowth.id)

/-- The scalar curvature jets follow from the original metric jets and the scalar limit. -/
theorem polynomial_chartScalar (hg : PolynomialJetGrowth C.gram)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0)) :
    PolynomialJetGrowth (fun x => metricScalarAt g (C.chart x)) := by
  have hU := C.chart.open_source
  have hUt : C.chart.source ∈ ∞₄ := by
    rw [C.source_eq]
    exact tendsto_comap.eventually (eventually_gt_atTop _)
  have hθ : ContDiffOn ℝ ∞ radialDirection C.chart.source := by
    intro x hx
    have hn := C.start_pos.trans ((C.source_iff x).mp hx)
    exact (((contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hn)).inv hn.ne').smul
      contDiffAt_id).contDiffWithinAt
  have hA : ContDiffOn ℝ ∞ C.radialGram C.chart.source :=
    (C.gram_smooth.clm_apply hθ).clm_apply hθ
  have hP : PolynomialJetGrowth C.radialGram := PolynomialJetGrowth.clm_apply_on hU hUt
    (C.gram_smooth.clm_apply hθ) hθ
    (PolynomialJetGrowth.clm_apply_on hU hUt C.gram_smooth hθ hg
      polynomialJetGrowth_radialDirection)
    polynomialJetGrowth_radialDirection
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hR
  rw [sub_zero] at hsub
  have hAe : C.radialGram =ᶠ[∞₄] fun x => (1 - metricScalarAt g (C.chart x))⁻¹ :=
    Filter.Eventually.mono hUt (fun _ hx => C.radialGram_eq hx)
  have hAlim : Tendsto C.radialGram ∞₄ (𝓝 1) := by
    simpa only [inv_one] using ((hsub.inv₀ one_ne_zero).congr' hAe.symm)
  let ψ := fun t : ℝ => 1 - t⁻¹
  have hψ : ContDiffOn ℝ ∞ ψ (Ioi 0) :=
    contDiffOn_const.sub (contDiffOn_id.inv (fun t (ht : 0 < t) => ht.ne'))
  have hp : (1 : ℝ) ∈ Ioi 0 := (zero_lt_one : (0 : ℝ) < 1)
  apply (hP.comp_at_limit hU isOpen_Ioi hUt hA hψ hp hAlim).congr
  filter_upwards [hAe] with x hx
  simp [ψ, hx]

end NormalEndChart
end BryantBlueprint
