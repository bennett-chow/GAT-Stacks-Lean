/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalProductCharts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedAnchorRadius

/-! # Two-sided time distortion for the original translated metric charts -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.LocalBarrier
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage.OriginalProductCharts
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {S : ClosedFlowSource.{u}} {h : SmoothRiemannianMetric (𝓡 3) RoundLink}
    {o : RoundLink} {G : ℕ → ℝ → SmoothRiemannianMetric I₄ S.Space} {s : ℕ → ℝ}
    {mark : ℕ → S.Space} {u : ℝ} (E : OriginalProductCharts S h o G s mark u)
local notation "m" => SmoothRiemannianMetric.prod (euclideanMetric (E := ℝ)) h
local notation "O" => ((0 : ℝ),o)

/-- All marked geometric estimates pass unchanged to an actual subsequence. -/
def reindex (k : ℕ → ℕ) (hk : StrictMono k) :
    OriginalProductCharts S h o (G ∘ k) (s ∘ k) (mark ∘ k) u where
  chart n := E.chart (k n)
  marked := hk.tendsto_atTop.eventually E.marked
  metric := fun R hR L hL => hk.tendsto_atTop.eventually (E.metric R hR L hL)
  curvature := by
    obtain ⟨δ,hδ,C,hC⟩ := E.curvature
    exact ⟨δ,hδ,C,fun j R hR => hk.tendsto_atTop.eventually (hC j R hR)⟩

private theorem metric_inner_time_le {g : ℝ → SmoothRiemannianMetric I₄ S.Space}
    {a b C : ℝ} {y : S.Space} (hC : ∀ t ∈ Icc a b, curvDerivNorm 0 (g t) y ≤ C)
    (hF : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b))
    {t r : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) (v : TangentSpace I₄ y) :
    (g t).inner y v v ≤ Real.exp (8 * C * |t-r|) * (g r).inner y v v := by
  have hRic (p : ℝ) (hp : p ∈ Icc a b) (z : S.Space) (hz : z ∈ ({y} : Set S.Space))
      (V : TangentSpace I₄ z) :
      |ricciTensor (g p) z V V| ≤ (4*C)*(g p).inner z V V := by
    have he : z = y := hz
    subst z
    have h := abs_ricciTensor_le_pred_mul_rmNorm (g p) y V
    rw [← curvDerivNorm_zero_eq_sqrt_normSq] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg ..)
    have hn : 0 ≤ curvDerivNorm 0 (g p) y := Real.sqrt_nonneg _
    norm_num [Euc]
    linarith only [hn,hC p hp]
  have hh := metric_inner_le_exp_of_local_ricci g hF.equation hRic ht hr (mem_singleton y) v
  simpa only [show 2*(4*C) = 8*C by ring] using hh

/-- For a prescribed time radius and a local curvature bound, the comparison loss is
an explicit exponential in the difference between the physical and retained clocks.
The coefficient has no dependence on the size of the marked product ball. -/
theorem exists_distortion (hu : u < 0) (hs : Tendsto s atTop (𝓝 u))
    (hF : ∀ a b : ℝ, b < 0 → ∀ᶠ n in atTop,
      RicciFlow.Geometry.Flow.IsRicciFlowOn (G n) (Icc a b)) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ R : ℝ, 0 ≤ R → ∀ L : ℝ, 1 < L →
      ∀ᶠ n in atTop, let K := riemannianClosedBallOf m O R
        K ⊆ (E.chart n).source ∧ ∀ t : ℝ, |t-u| ≤ δ → ∀ q ∈ K, ∀ v : TangentSpace J q,
          let W := mfderiv J I₄ (E.chart n) q v
          let D := L^2 * Real.exp (C * |t-s n|)
          (m).inner q v v ≤ D * (G n t).inner (E.chart n q) W W ∧
            (G n t).inner (E.chart n q) W W ≤ D * (m).inner q v v := by
  obtain ⟨δ,hδ,A,hA⟩ := E.curvature
  let η := min δ (-u/2)
  have hη : 0 < η := lt_min hδ (by linarith)
  let C := max (A 0) 0
  have hC : 0 ≤ C := le_max_right ..
  have htime (t : ℝ) : |t-u| ≤ η ↔ t ∈ Icc (u-η) (u+η) := by
    rw [abs_le,mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hηu : u+η < 0 := by dsimp [η]; linarith [min_le_right δ (-u/2)]
  refine ⟨η,hη,8*C,by positivity,?_⟩
  intro R hR L hL
  have hs₀ := Metric.tendsto_nhds.mp hs η hη
  filter_upwards [E.metric R hR L hL,hA 0 R hR,hF _ _ hηu,hs₀] with n hn hcurv hflow hsn
  refine ⟨hn.1,?_⟩
  intro t ht q hq v
  let y := E.chart n q
  let w := mfderiv J I₄ (E.chart n) q v
  have ht' := (htime t).mp ht
  have hs' := (htime (s n)).mp ((show |s n-u| < η from hsn).le)
  have hRm (q₁ : ℝ) (hq₁ : q₁ ∈ Icc (u-η) (u+η)) : curvDerivNorm 0 (G n q₁) y ≤ C :=
    (hcurv q hq q₁ (((htime q₁).mpr hq₁).trans (min_le_left ..))).trans (le_max_left ..)
  have h₁ := metric_inner_time_le hRm hflow hs' ht' w
  have h₂ := metric_inner_time_le hRm hflow ht' hs' w
  rw [abs_sub_comm (s n)] at h₁
  have hb := hn.2 q hq v
  have he := Real.exp_nonneg (8*C*|t-s n|)
  exact ⟨hb.1.trans ((mul_le_mul_of_nonneg_left h₁ (sq_nonneg L)).trans_eq (by ring)),
    h₂.trans ((mul_le_mul_of_nonneg_left hb.2 he).trans_eq (by ring))⟩


/-- Every prescribed multiplicative accuracy holds on a positive time interval
around the limiting clock. The time width is independent of the product-ball radius;
the beginning of the sequence may depend on that radius. -/
theorem exists_quadratic_window (hu : u < 0) (hs : Tendsto s atTop (𝓝 u))
    (hF : ∀ a b : ℝ, b < 0 → ∀ᶠ n in atTop,
      RicciFlow.Geometry.Flow.IsRicciFlowOn (G n) (Icc a b)) (L : ℝ) (hL : 1 < L) :
    ∃ τ > (0 : ℝ), ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      let K := riemannianClosedBallOf m O R
      K ⊆ (E.chart n).source ∧ ∀ t : ℝ, |t-u| ≤ τ → ∀ q ∈ K, ∀ v : TangentSpace J q,
        let W := mfderiv J I₄ (E.chart n) q v
        (m).inner q v v ≤ L^2 * (G n t).inner (E.chart n q) W W ∧
          (G n t).inner (E.chart n q) W W ≤ L^2 * (m).inner q v v := by
  obtain ⟨δ,hδ,C,hC,h⟩ := E.exists_distortion hu hs hF
  let τ := min δ (Real.log L / (2*(C+1)))
  have hL₀ := zero_lt_one.trans hL
  have hτ : 0 < τ := lt_min hδ (div_pos (Real.log_pos hL) (by positivity))
  have hL' : 1 < Real.sqrt L := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hL
  refine ⟨τ,hτ,?_⟩
  intro R hR
  filter_upwards [h R hR (Real.sqrt L) hL',Metric.tendsto_nhds.mp hs τ hτ] with n hn hsn
  refine ⟨hn.1,?_⟩
  intro t ht q hq v
  have h₀ := hn.2 t (ht.trans (min_le_left ..)) q hq v
  have htime : |t-s n| ≤ 2*τ := by
    have htri := abs_sub_le t u (s n)
    rw [abs_sub_comm u] at htri
    linarith only [htri,ht,show |s n-u| < τ from hsn]
  have hlog : C * |t-s n| ≤ Real.log L := by
    have h' := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp
      (show τ ≤ Real.log L / (2*(C+1)) from min_le_right ..)
    nlinarith only [mul_le_mul_of_nonneg_left htime hC,h',hτ]
  have hfac : (Real.sqrt L)^2 * Real.exp (C*|t-s n|) ≤ L^2 := by
    rw [Real.sq_sqrt hL₀.le,pow_two]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hlog).trans_eq
      (Real.exp_log hL₀)) hL₀.le
  exact ⟨h₀.1.trans (mul_le_mul_of_nonneg_right hfac (metric_inner_self_nonneg ..)),
    h₀.2.trans (mul_le_mul_of_nonneg_right hfac (metric_inner_self_nonneg ..))⟩

end BryantBlueprint.SmoothCylindricalModel.AnchoredBlowdownStage.OriginalProductCharts
