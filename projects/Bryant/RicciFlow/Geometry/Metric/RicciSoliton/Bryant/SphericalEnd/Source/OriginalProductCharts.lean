/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BufferedTranslatedTube
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageInverseMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TranslatedCompactDistance
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

/-! # Anchored original closed-flow charts of a translated physical product -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩




open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))


variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

open BryantLaw
local notation "I₃" => 𝓡 3
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

local notation "J" => ModelWithCorners.prod 𝓘(ℝ) I₃

/-- One marking into the original twice-rescaled closed manifolds supplies both the
ambient metric at the retained times and curvature on a common two-sided strip.
The constants controlling curvature are independent of the spatial ball. -/
structure OriginalProductCharts (S : ClosedFlowSource) (h : SmoothRiemannianMetric I₃ RoundLink)
    (o : RoundLink) (G : ℕ → ℝ → SmoothRiemannianMetric I₄ S.Space)
    (clock : ℕ → ℝ) (mark : ℕ → S.Space) (u : ℝ) where
  chart : ℕ → PartialDiffeomorph J I₄ (ℝ × RoundLink) S.Space ∞
  marked : ∀ᶠ n in atTop, chart n (0, o) = mark n
  metric :
    let m := (euclideanMetric (E := ℝ)).prod h
    ∀ R : ℝ, 0 ≤ R → ∀ L : ℝ, 1 < L → ∀ᶠ n in atTop,
      let K := riemannianClosedBallOf m (0, o) R
      K ⊆ (chart n).source ∧ ∀ q ∈ K, ∀ v : TangentSpace J q,
        let W := mfderiv J I₄ (chart n) q v
        m.inner q v v ≤ L^2 * (G n (clock n)).inner (chart n q) W W ∧
          (G n (clock n)).inner (chart n q) W W ≤ L^2 * m.inner q v v
  curvature :
    let m := (euclideanMetric (E := ℝ)).prod h
    ∃ δ > (0 : ℝ), ∃ C : ℕ → ℝ, ∀ j, ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      ∀ q ∈ riemannianClosedBallOf m (0, o) R, ∀ t : ℝ, |t-u| ≤ δ →
        curvDerivNorm j (G n t) (chart n q) ≤ C j

open SteadyTranslation

include htan hT hε hzero in
/-- Lift the single calibrated translation of the physical sections back through the
first blowup maps. Even the comparison on arbitrarily long axial pieces uses one
fixed positive time interval and the same curvature constants. -/
theorem original_product_charts_of_buffered_levels (α : RoundLink) (hu : u < 0)
    (ho : Tendsto order atTop atTop) (K : ℕ → Set M)
    (htrack : ∀ n, (A n).TracksPhysicalCurvature H hdom (K n))
    (L : BufferedCompactLevelLimit H x₀ (fun n => (d n : ℝ)) hd α) :
    Nonempty (OriginalProductCharts S L.limitMetric α
      (fun n r => (A (L.index n)).metricAtSecondTime hdom r)
      (fun n => sliceTime A (L.index n)) (fun n => (A (L.index n)).mark) u) := by
  let := H.connected
  let σ := L.index
  let d₀ n := (d (σ n) : ℝ)
  let Ψ := canonicalMetricFamily g (-f) 0 H.complete H.steady
  let gₙ n := scaleMetric (d₀ n^2) (sq_pos_of_pos (hd _)) g
  let m := (euclideanMetric (E := ℝ)).prod L.limitMetric
  let o : ℝ × RoundLink := (0,α)
  let G n := (A (σ n)).metricAtSecondTime hdom
  let s n := sliceTime A (σ n)
  obtain ⟨a,ha,φ,hsrc,hmark,_,hquad,δ,hδ,C,hc⟩ := L.exists_translated_tube hzero
  have hq (R : ℝ) (B : ℝ) (hB : 1 < B) :
      ∀ᶠ n in atTop, ∀ q ∈ riemannianClosedBallOf m o R, ∀ v : TangentSpace J q,
        let W := mfderiv J I₄ (φ n) q v
        m.inner q v v ≤ B^2*(gₙ n).inner (φ n q) W W ∧
          (gₙ n).inner (φ n q) W W ≤ B^2*m.inner q v v := by
    have h := hquad _ (isCompact_axial_product_ball L.limitMetric o R) B hB
    simpa only [zero_div, canonicalMetricFamily_zero] using h
  have hphys (R : ℝ) (hR : 0 ≤ R) : ∀ᶠ n in atTop,
      ∀ q ∈ riemannianClosedBallOf m o R,
        φ n q ∈ riemannianClosedBallOf (gₙ n) (x₀ (σ n)) (2*R) := by
    filter_upwards [hq (3*R+1) 2 (by norm_num)] with n hn
    intro q hq
    have ho' : o ∈ riemannianClosedBallOf m o R := by
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le
    have hd' := (ambient_distance_comparison_on_ball m (gₙ n) (φ n) o hR
      (by norm_num : 0 < (2:ℝ)) (isCompact_axial_product_ball L.limitMetric)
      ((hsrc n) ▸ subset_univ _) hn ho' hq).2
    have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
    rw [ENNReal.toReal_ofReal hR] at h₁
    change riemannianEDistOf _ _ _ ≤ _
    rw [← hmark]
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (gₙ n) (φ n o) (φ n q))]
    exact ENNReal.ofReal_le_ofReal (hd'.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
  let χ n := (φ n).trans (A (σ n)).comparison.symm
  have hR (R : ℝ) := (hT.comp L.increasing.tendsto_atTop).eventually_ge_atTop (2*(2*R+1))
  have hsmall := (hε.comp L.increasing.tendsto_atTop).eventually_le_const
    (by norm_num : (0 : ℝ) < 1/2)
  have horig (R : ℝ) (hR₀ : 0 ≤ R) : ∀ᶠ n in atTop, ∀ q ∈ riemannianClosedBallOf m o R,
      q ∈ (χ n).source ∧ ∀ W : TangentSpace I₄ (φ n q),
        let Y := mfderiv I₄ I₄ ((A (σ n)).comparison.symm : M → S.Space) (φ n q) W
        (1-ε (σ n))*(G n (s n)).inner (χ n q) Y Y ≤ (gₙ n).inner (φ n q) W W ∧
          (gₙ n).inner (φ n q) W W ≤ (1+ε (σ n))*(G n (s n)).inner (χ n q) Y Y := by
    filter_upwards [hphys R hR₀,hR R,hsmall] with n hn hnR hnε
    intro q hq
    change 2*(2*R+1) ≤ T (σ n) at hnR
    have h := (A (σ n)).inverse_metric_at_clock hdom (2*R) (by positivity)
      (by linarith only [hnR,(A (σ n)).radius_pos]) hnε _ (hn q hq)
    have hφ : q ∈ (φ n).source := (hsrc n) ▸ mem_univ q
    exact ⟨⟨hφ,h.1⟩,h.2⟩
  refine ⟨⟨χ,?_,?_,?_⟩⟩
  · filter_upwards [(hT.comp L.increasing.tendsto_atTop).eventually_ge_atTop 0] with n hn
    have hO : (A (σ n)).mark ∈ (A (σ n)).comparison.source := (A (σ n)).control.1 (by
      change riemannianEDistOf _ _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
    change (A (σ n)).comparison.symm (φ n o) = _
    exact (congrArg (fun y => (A (σ n)).comparison.symm y) ((hmark n).trans
      (A (σ n)).comparison_mark.symm)).trans ((A (σ n)).comparison.left_inv' hO)
  · intro m₀ R hR₀ B hB
    have hB₀ := zero_lt_one.trans hB
    have he₁ := (hε.comp L.increasing.tendsto_atTop).eventually_le_const (sub_pos.mpr hB)
    have he₂ := (hε.comp L.increasing.tendsto_atTop).eventually_le_const
      (sub_pos.mpr ((div_lt_one hB₀).mpr hB))
    have hsqrt : 1 < Real.sqrt B := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hB
    filter_upwards [horig R hR₀,hq R (Real.sqrt B) hsqrt,he₁,he₂]
      with n hn hh e₁ e₂
    refine ⟨fun q h => (hn q h).1,?_⟩
    intro q hq v
    obtain ⟨hs,hi⟩ := hn q hq
    let F := (A (σ n)).comparison.symm
    let W := mfderiv J I₄ (φ n) q v
    let Y := mfderiv I₄ I₄ (F : M → S.Space) (φ n q) W
    have hφ : q ∈ (φ n).source := hs.1
    have hF : φ n q ∈ F.source := hs.2
    have hder : mfderiv J I₄ (χ n) q v = Y := mfderiv_comp_apply q
      ((F.contMDiffOn_toFun _ hF).contMDiffAt (F.open_source.mem_nhds hF)
        |>.mdifferentiableAt (by simp))
      (((φ n).contMDiffOn_toFun _ hφ).contMDiffAt ((φ n).open_source.mem_nhds hφ)
        |>.mdifferentiableAt (by simp)) v
    dsimp only
    rw [hder]
    obtain ⟨h₁,h₂⟩ := hh q hq v
    rw [Real.sq_sqrt hB₀.le] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := hi W
    let Z := (G n (s n)).inner (χ n q) Y Y
    have hZ : 0 ≤ Z := metric_inner_self_nonneg _ _ _
    change ε (σ n) ≤ B-1 at e₁
    change ε (σ n) ≤ 1-1/B at e₂
    have hlo : Z/B ≤ (1-ε (σ n))*Z := by
      rw [div_eq_inv_mul]
      apply mul_le_mul_of_nonneg_right _ hZ
      simpa only [one_div] using (show 1/B ≤ 1-ε (σ n) by linarith)
    have hup : (1+ε (σ n))*Z ≤ B*Z :=
      mul_le_mul_of_nonneg_right (by linarith) hZ
    have hle := (div_le_iff₀ hB₀).mp (hlo.trans h₃)
    constructor
    · exact h₁.trans ((mul_le_mul_of_nonneg_left (h₄.trans hup) hB₀.le).trans_eq (by ring))
    · exact hle.trans ((mul_le_mul_of_nonneg_right h₂ hB₀.le).trans_eq (by ring))
  · intro m₀
    let η := min (δ/3) (min (-u/4) (1/2))
    have hη : 0 < η := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
    refine ⟨η,hη,fun j => C j+1,?_⟩
    intro j R hR₀
    have ht := (tendsto_sliceTime A hε).comp L.increasing.tendsto_atTop
    have hs₀ : ∀ᶠ n in atTop, |s n - u| < η := Metric.tendsto_nhds.mp ht η hη
    have he₀ := (hε.comp L.increasing.tendsto_atTop).eventually_lt_const (show 0 < -u/2 by linarith)
    filter_upwards [hphys R hR₀, hc j _ (isCompact_axial_product_ball L.limitMetric o R),
      hs₀,he₀,hsmall,hR R,(ho.comp L.increasing.tendsto_atTop).eventually_ge_atTop j,
      (hT.comp L.increasing.tendsto_atTop).eventually_ge_atTop (1-u)] with n hn hC hsn he hε₂ hnR
      hjo hnT
    intro q hq r hr
    let k := σ n
    have hη₁ : η ≤ δ/3 := min_le_left ..
    have hη₂ : η ≤ -u/4 := (min_le_right ..).trans (min_le_left ..)
    have hη₃ : η ≤ 1/2 := (min_le_right ..).trans (min_le_right ..)
    have hI : r ∈ Icc (-(T k)) (-(ε k)) := by
      change 1-u ≤ T (σ n) at hnT
      change ε (σ n) < -u/2 at he
      dsimp [k]
      obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
      constructor <;> linarith
    have htδ : |r-s n| ≤ δ := by
      have hl := abs_sub_le r u (s n)
      rw [abs_sub_comm u] at hl
      linarith
    have hεk := (Classical.choice (A k).control.2).eps_pos
    have h := (scaled_curvature_tracking A htan hT hε hzero H K htrack k hεk).2
    have hball : φ n q ∈ riemannianClosedBallOf g (x₀ k) (((A k).radius + T k)/(d k : ℝ)) := by
      have heq := riemannianClosedBallOf_scaleMetric ((d k : ℝ)^2) (sq_pos_of_pos (hd k)) g
        (x₀ k) (((A k).radius + T k)/(d k : ℝ))
      rw [Real.sqrt_sq (hd k).le,mul_div_cancel₀ _ (hd k).ne'] at heq
      rw [← heq]
      change 2*(2*R+1) ≤ T (σ n) at hnR
      exact (hn q hq).trans (ENNReal.ofReal_le_ofReal (by dsimp only [k]
                                                          linarith [(A (σ n)).radius_pos]))
    have hcmp := (h _ (Or.inr hball)).2 r hI j hjo
    rw [physicalMetric_eq_stage A htan hT hε hzero k] at hcmp
    have hbound := hC q hq (r-s n) htδ
    have hdiff := (abs_lt.mp hcmp).2
    change curvDerivNorm j (G n r) (χ n q) ≤ C j+1
    change curvDerivNorm j (G n r) (χ n q) -
      curvDerivNorm j (scaleMetric (d₀ n^2) (sq_pos_of_pos (hd k))
        (Ψ ((r-s n)/d₀ n^2))) (φ n q) < ε k at hdiff
    change curvDerivNorm j (scaleMetric (d₀ n^2) (sq_pos_of_pos (hd k))
      (Ψ ((r-s n)/d₀ n^2))) (φ n q) ≤ C j at hbound
    change ε k ≤ 1/2 at hε₂
    linarith only [hdiff,hbound,hε₂]

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
