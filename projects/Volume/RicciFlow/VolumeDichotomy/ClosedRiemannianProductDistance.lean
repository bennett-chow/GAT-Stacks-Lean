/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRiemannianProductLength
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Exact intrinsic Pythagoras, with infinite distances retained -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The sharp lower bound follows from calibrating actual C¹ competitors. -/
theorem riemannian_product_hypotenuse_le
    (g : SmoothRiemannianMetric I M) (x y : M) (a c : ℝ) :
    ENNReal.ofReal (Real.sqrt ((riemannianEDistOf g x y).toReal ^ 2 + (c - a) ^ 2)) ≤
      riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (x,a) (y,c) := by
  by_contra hn
  have ht := lt_of_not_ge hn
  obtain ⟨γ,h0,h1,hγ,hlen⟩ := exists_metricCurveSpeed_integral_lt
    (g.prod (euclideanMetric (E := ℝ))) (x,a) (y,c)
      (Real.sqrt ((riemannianEDistOf g x y).toReal ^ 2 + (c - a) ^ 2)) ht
  have hlow := product_curve_integral_ge_hypotenuse g γ hγ
  rw [h0,h1] at hlow
  exact (not_lt_of_ge hlow) hlen

/-- Finite transverse distance is approximated by actual C¹ curves; their
vertical lifts give the sharp upper bound without transverse completeness. -/
theorem riemannian_product_edist_le_hypotenuse_of_finite
    (g : SmoothRiemannianMetric I M) (x y : M) (a c : ℝ)
    (hd : riemannianEDistOf g x y ≠ ⊤) :
    riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (x,a) (y,c) ≤
      ENNReal.ofReal (Real.sqrt ((riemannianEDistOf g x y).toReal ^ 2 + (c - a) ^ 2)) := by
  let d := (riemannianEDistOf g x y).toReal
  let r : ℕ → ℝ := fun n => d + 1 / ((n : ℝ) + 1)
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hp (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) :=
    one_div_pos.mpr (lt_add_of_le_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hr0 (n : ℕ) : 0 < r n := add_pos_of_nonneg_of_pos hd0 (hp n)
  have hr (n : ℕ) : riemannianEDistOf g x y < ENNReal.ofReal (r n) := by
    rw [← ENNReal.ofReal_toReal hd]
    exact (ENNReal.ofReal_lt_ofReal_iff (hr0 n)).mpr (lt_add_of_pos_right d (hp n))
  have hb (n : ℕ) :
      riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (x,a) (y,c) ≤
        ENNReal.ofReal (Real.sqrt ((r n) ^ 2 + (c - a) ^ 2)) := by
    obtain ⟨η,h0,h1,hη,hshort⟩ := exists_metricCurveSpeed_integral_lt g x y (r n) (hr n)
    have hu := product_edist_le_hypotenuse_of_curve g η hη a c
    rw [h0,h1] at hu
    have hL0 : 0 ≤ ∫ t in (0 : ℝ)..1, metricCurveSpeed g η t :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.sqrt_nonneg _)
    refine hu.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    exact add_le_add ((sq_le_sq₀ hL0 (hr0 n).le).mpr hshort.le) (le_refl ((c - a) ^ 2))
  have hrLim : Tendsto r atTop (𝓝 d) := by
    simpa only [r, add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => d) atTop (𝓝 d)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((hrLim.pow 2).add_const ((c - a) ^ 2))
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs
  exact ge_of_tendsto' hlim hb

private theorem extended_hypotenuse_of_finite (D : ℝ≥0∞) (hD : D ≠ ⊤) (δ : ℝ) :
    (D ^ 2 + (ENNReal.ofReal |δ|) ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (D.toReal ^ 2 + δ ^ 2)) := by
  have hfirst : D ^ 2 = ENNReal.ofReal (D.toReal ^ 2) :=
    (congrArg (fun q : ℝ≥0∞ => q ^ 2) (ENNReal.ofReal_toReal hD)).symm.trans
      (ENNReal.ofReal_pow ENNReal.toReal_nonneg 2).symm
  have hsecond : (ENNReal.ofReal |δ|) ^ 2 = ENNReal.ofReal (|δ|^2) :=
    (ENNReal.ofReal_pow (abs_nonneg δ) 2).symm
  have hp : D ^ 2 + (ENNReal.ofReal |δ|) ^ 2 = ENNReal.ofReal (D.toReal ^ 2 + δ ^ 2) := by
    refine (congrArg₂ (fun p q : ℝ≥0∞ => p + q) hfirst hsecond).trans ?_
    refine (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm.trans ?_
    exact congrArg ENNReal.ofReal (congrArg (fun r : ℝ => D.toReal ^ 2 + r) (sq_abs δ))
  rw [hp, ENNReal.ofReal_rpow_of_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow]

/-- Exact extended-distance Pythagoras for the actual orthogonal product.
The infinite case is not discarded by taking `toReal`: projection forces
infinite total distance whenever the transverse intrinsic distance is infinite. -/
theorem riemannianEDistOf_prod_real_pythagorean
    (g : SmoothRiemannianMetric I M) (x y : M) (a c : ℝ) :
    riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (x,a) (y,c) =
      ((riemannianEDistOf g x y) ^ 2 + (edist a c) ^ 2) ^ (1 / 2 : ℝ) := by
  by_cases hd : riemannianEDistOf g x y = ⊤
  · have ht : riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (x,a) (y,c) = ⊤ := by
      apply top_unique
      simpa only [hd] using riemannianEDistOf_fst_le_prod g
        (euclideanMetric (E := ℝ)) (x,a) (y,c)
    rw [ht,hd]
    norm_num
  · calc
      _ = ENNReal.ofReal (Real.sqrt ((riemannianEDistOf g x y).toReal ^ 2 + (c - a) ^ 2)) :=
        le_antisymm (riemannian_product_edist_le_hypotenuse_of_finite g x y a c hd)
          (riemannian_product_hypotenuse_le g x y a c)
      _ = ((riemannianEDistOf g x y) ^ 2 + (ENNReal.ofReal |c - a|) ^ 2) ^ (1 / 2 : ℝ) :=
        (extended_hypotenuse_of_finite _ hd (c - a)).symm
      _ = _ := by rw [edist_dist,Real.dist_eq,abs_sub_comm a c]

/-- The native WithLp 2 distance function is exactly the intrinsic product
distance when its transverse distance is defined by the given metric.
This retains infinite component distances and assumes no ambient distance law. -/
theorem riemannianEDistOf_prod_real_eq_withLp
    (g : SmoothRiemannianMetric I M) (x y : M) (a c : ℝ) :
    let : EDist M := ⟨riemannianEDistOf g⟩
    riemannianEDistOf (g.prod (euclideanMetric (E := ℝ))) (x,a) (y,c) =
      edist (WithLp.toLp 2 (x,a)) (WithLp.toLp 2 (y,c)) := by
  let : EDist M := ⟨riemannianEDistOf g⟩
  have hp := WithLp.prod_edist_eq_add (p := 2) (α := M) (β := ℝ)
    (by norm_num) (WithLp.toLp 2 (x,a)) (WithLp.toLp 2 (y,c))
  have hbase (z w : M) : edist z w = riemannianEDistOf g z w := rfl
  have he : edist (WithLp.toLp 2 (x,a)) (WithLp.toLp 2 (y,c)) =
      ((riemannianEDistOf g x y) ^ 2 + (edist a c) ^ 2) ^ (1 / 2 : ℝ) := by
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd, hbase,
      ENNReal.toReal_ofNat, ENNReal.rpow_two] using hp
  exact (riemannianEDistOf_prod_real_pythagorean g x y a c).trans he.symm

end RicciFlow.VolumeDichotomy
