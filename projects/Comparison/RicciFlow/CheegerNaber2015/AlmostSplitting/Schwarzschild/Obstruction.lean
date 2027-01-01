/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ComponentObstruction
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.DifferentialBound
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.GramIntegral

/-! # The collapsed Ricci-flat counterexample for both pointwise gradient conventions -/

noncomputable section

open Manifold Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ENNReal

namespace DifferentialGeometry.Schwarzschild

/-- In dimension five and target rank three, every positive input tolerance admits a complete,
globally Ricci-flat counterexample at R = 1/8. Both the full directional derivative and the
componentwise splitting predicate satisfy that tolerance. The mass of the original unit ball
can be chosen below any positive bound. -/
theorem exists_operator_splitting_with_prescribed_level_distortion {δ ν : ℝ} (hδ : 0 < δ)
    (hν : 0 < ν) (e : Direction) :
    ∃ m : ℝ, ∃ hm : 0 < m,
      RiemannianMetricComplete (metric m hm) ∧
      (∀ p : chartDomain, ∀ v w : TangentSpace 𝓘(ℝ, Model) p,
        ricciTensor (metric m hm) p v w = 0) ∧
      metricVolume hm (riemannianBallOf (metric m hm) (boltLine e 0) 1) < ENNReal.ofReal ν ∧
      IsComponentSplittingOnBall (metric m hm) (cartComponent m e) (boltLine e 0) (1 / 4) δ ∧
      (∀ z ∈ splitBall hm e, ∀ v : TangentSpace 𝓘(ℝ, Model) z,
        ‖tupleDifferential m e z v‖ ≤ (1 + δ) * Real.sqrt ((metric m hm).inner z v v)) ∧
      cartTuple m e (boltLine e 0) = 0 ∧ sourceLevel hm e = {boltLine e 0} ∧
      ∀ ψ : riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8) → sourceLevel hm e,
        ∃ x y : riemannianBallOf (metric m hm) (boltLine e 0) (1 / 8),
          (1 / 8 : ℝ) ≤ |(riemannianEDistOf (metric m hm) x.val y.val).toReal -
            dist (WithLp.toLp 2 (cartTuple m e x.val,ψ x))
              (WithLp.toLp 2 (cartTuple m e y.val,ψ y))| := by
  let K := unitMassConstant.toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  let η := min δ (ν/(K+1))
  have hη : 0 < η := lt_min hδ (div_pos hν (by linarith))
  obtain ⟨m,hm,hm₁,hg,hE⟩ := exists_mass_parameter hη
  have hηδ : η ≤ δ := min_le_left ..
  have hsmall : 2*m ≤ ν/(K+1) := hg.trans (min_le_right ..)
  rw [le_div_iff₀ (by linarith)] at hsmall
  have hmass : ENNReal.ofReal m * unitMassConstant < ENNReal.ofReal ν := by
    rw [← ENNReal.ofReal_toReal unitMassConstant_ne_top,← ENNReal.ofReal_mul hm.le]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hm.le hK)).mpr
    change m*K < ν
    nlinarith [mul_nonneg hm.le hK]
  have hquarter : m ≤ 1/4 := hm₁.trans (by norm_num)
  refine ⟨m,hm,metric_complete hm,ricciTensor_eq_zero hm,
    (volume_unitBall_upper hm (hm₁.trans (by norm_num)) e).trans_lt hmass,
    (componentSplitting hm hm₁ e hη hg hE).mono hηδ,?_,by simp [boltLine,cartTuple_bolt hm],
    zero_fiber_on_riemannian_ball hm hquarter e,
    every_original_fiber_map_has_distortion hm hquarter e⟩
  intro z hz v
  exact (norm_tupleDifferential_le hm hquarter e hz v).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (hg.trans hηδ) _) (Real.sqrt_nonneg _))

end DifferentialGeometry.Schwarzschild
