/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Covering.BadCenters
import RicciFlow.CheegerNaber2015.Slicing.Covering.LargeScale
import RicciFlow.CheegerNaber2015.Slicing.GoodScaleBounds
import RicciFlow.CheegerNaber2015.Laplacian.HigherOrder
import RicciFlow.CheegerNaber2015.Laplacian.NativeVariationEstimate

/-!
# The exceptional image estimate for the Slicing Theorem

The tolerances are chosen before the manifold. The higher-order estimate
controls both positive singular radii and the total charge in (1.40).
Outside their images, every radius up to one admits a triangular correction.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Equation (1.35) and the all-radii correction on its complement. The
exceptional set is the full image of (1.33) at the selected scale tolerance.
All its points are charged to the actual signed prefix Laplacians. -/
theorem exists_slicing_exceptional_image_bound (n : ℕ) (hn : 2 ≤ n) {ε b : ℝ}
    (hε : 0 < ε) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g) (p : M)
      (u : Fin (n - 2) → M → ℝ) {d : ℝ},
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) →
      IsComponentSplittingOnBall g u p 2 d → d ≤ δ →
      ∃ A : Set M, volume (euclideanTuple u '' A) ≤ ENNReal.ofReal b ∧
        ∀ x ∈ riemannianBallOf g p 1, x ∉ A → ∀ r : ℝ, 0 < r → r ≤ 1 →
          ∃ L : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ, L.IsLowerTriangular ∧ (∀ j, 0 < L j j) ∧
            IsComponentSplittingOnBall g (fun i y => ∑ j, L i j * u j y) x r ε := by
  classical
  let k := n - 2
  let I := Eucl n
  have hdim : Module.finrank ℝ (Euc n) = n := by simp
  have hn' : 0 < Module.finrank ℝ (Euc n) := by omega
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨hn'.ne'⟩
  obtain ⟨η, C, hη, _, hη1, hC, hbounds⟩ := exists_slicing_estimates_above_singularScale.{u} n hn hε
  obtain ⟨τ, θ₀, hτ, hθ₀, hscale⟩ := exists_uniform_singularScale_upper_bound.{u}
    (I := I) hn' k (ρ := 1 / 32) (by norm_num) (by norm_num) hη
  obtain ⟨t, ht, _, hfix⟩ := exists_slicing_fixed_ball_splitting.{u}
    (I := I) hn' (ρ := 1 / 2) (by norm_num) (by norm_num) hε
  let F := 2 * C * C ^ 3 * η⁻¹ * 2 ^ k * (k : ℝ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let θ := min θ₀ (b / (F + 1))
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  have hbudget : F * θ ≤ b := by
    have hh := (le_div_iff₀ (by positivity : 0 < F + 1)).mp (min_le_right θ₀ (b / (F + 1)))
    change F * min θ₀ (b / (F + 1)) ≤ b
    dsimp [θ] at hθ
    linarith
  obtain ⟨α, _, _, ha⟩ := exists_higherOrderSplittingEstimates_of_two_le_dimension.{u} n hn
  obtain ⟨d₀, hd₀, _, hhigh⟩ := ha θ hθ
  let δ := min η (min τ (min t d₀))
  have hδ : 0 < δ := lt_min hη (lt_min hτ (lt_min ht hd₀))
  refine ⟨δ, hδ, (min_le_left _ _).trans hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p u d hRic hu hd
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hdη := hd.trans (min_le_left _ _)
  have hrest := hd.trans (min_le_right _ _)
  have hdτ := hrest.trans (min_le_left _ _)
  have htt := hrest.trans (min_le_right _ _)
  have hdt := htt.trans (min_le_left _ _)
  have hdd := htt.trans (min_le_right _ _)
  let U := riemannianBallOf g p (3 / 2)
  let μ := riemannianVolumeMeasure I M g
  have hcurv {e : ℝ} (hde : d ≤ e) (T : Set M) :
      ricciBoundedBelowOn g T (-((n - 1 : ℕ) : ℝ) * e) := by
    intro y _ v
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hde
      (neg_nonpos.mpr (Nat.cast_nonneg _))) (metric_inner_self_nonneg g y v)).trans (hRic y v)
  have hRicT : ricciBoundedBelowOn g (riemannianBallOf g p 3)
      (-((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ)) := by
    simpa only [hdim, mul_one] using hcurv (hdη.trans hη1) (riemannianBallOf g p 3)
  have hhighRic : ricciBoundedBelowOn g (riemannianBallOf g p 2) (((n - 1 : ℕ) : ℝ) * (-d₀)) := by
    simpa only [neg_mul, mul_neg] using hcurv hdd (riemannianBallOf g p 2)
  have horder := hhigh M g hg p k u hhighRic (hu.mono hdd)
  obtain ⟨σ, hσ⟩ := hu.exists_reference_representatives hg
  have hv (j : Fin k) : (σ j).variation U ≤ ENNReal.ofReal θ * μ U :=
    (horder.variation_lt (hg.closedEBall_isCompact p (3 / 2)) j.succ (hσ j)).le
  have hsmall := hscale M g hg p hRicT u hu hdτ hdη σ hσ (fun j =>
    (hv j).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl))
  obtain ⟨hw, hall⟩ := hbounds M g hg p u hRic hu hdη
  let he := hu.mono hdη
  refine ⟨he.singularBallLocus hg, ?_, ?_⟩
  · exact (he.measure_image_singularBallLocus_le hg hη1 hC (euclideanTuple u) volume σ hσ hv hw.1
      hsmall (fun x hx => (hall x hx).2.1) (fun x hx => (hall x hx).2.2)).trans
        (ENNReal.ofReal_le_ofReal hbudget)
  · intro x hx hgood r hr hr1
    by_cases hh : r ≤ 1 / 2
    · have hs : he.singularScale hg hx ≤ 0 := by
        by_contra! hpos
        exact hgood (he.mem_singularBallLocus hg hx hpos)
      exact (hall x hx).1 r hr (hs.trans hr.le) hh
    · refine ⟨1, Matrix.blockTriangular_one, fun j => by simp, ?_⟩
      have h := hfix M g hg p hRicT u hu hdt x hx r (le_of_not_ge hh) hr1
      simpa [Matrix.one_apply] using h

end DifferentialGeometry
