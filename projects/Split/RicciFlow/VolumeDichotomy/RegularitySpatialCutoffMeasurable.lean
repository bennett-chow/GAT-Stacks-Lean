/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffIntegral
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffMetric
import RicciFlow.VolumeDichotomy.RegularityGradientMeasurable
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationSpacetime
import RicciFlow.Geometry.Operator.Gradient.Polarization

/-! # Native spatial cutoff error measurability without joint smoothness -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- For the actual canonical cutoff, separate time differentiability and smooth
spatial slices suffice. The signed residual is the only scalar operator datum;
for a literal saturation of a heat coordinate it is an explicit measurable
multiple of the original gradient energy. -/
theorem measurable_regularitySpatialCutoff_error
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a b : ℝ} (hQ : 0 < Q) (hab : a < b) (hb : b < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (Y : ℝ → M → ℝ)
    (hspace : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Y t))
    (htime : ∀ t ∈ Icc a b, ∀ y, DifferentiableAt ℝ (fun s => Y s y) t)
    (hres : Measurable (fun z : Icc a b × M =>
      derivWithin (fun s => Y s z.2) (Icc a b) z.1.val-
        laplacian (LeviCivita (localSignScaledMetric hn Q hQ z.1.val))
          (localSignScaledMetric hn Q hQ z.1.val) (Y z.1.val) z.2)) :
    Measurable (fun z : Icc a b × M => regularityNativeCutoffError
      (localSignScaledMetric hn Q hQ) (Icc a b)
        (fun t y => Y t y*regularitySpatialCutoff hn Q χ R t y) z.1.val z.2) := by
  let G := localSignScaledMetric hn Q hQ
  let F := fun t y => scalarCanonicalPotential hn (t/Q) y
  let v := regularitySpatialCutoff hn Q χ R
  have hmetric := localSignScaledMetric_locallySmoothOn (a := a) hn hQ hb
  have hJ := uniqueDiffOn_Icc hab
  have hFt : ∀ y, ContinuousOn (fun t => F t y) (Icc a b) := by
    intro y t ht
    exact (scaledPotential_forced_heat hn hdim hQ
      (ht.2.trans_lt hb) y).continuousAt.continuousWithinAt
  have hFs : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F t) :=
    fun t _ => scalarCanonicalPotential_smooth hn (t/Q)
  have hvt : ∀ t ∈ Icc a b, ∀ y, DifferentiableAt ℝ (fun s => v s y) t := by
    intro t ht y
    exact (hχ.differentiable (by simp) _).comp t
      ((scaledPotential_forced_heat hn hdim hQ (ht.2.trans_lt hb) y).differentiableAt.div_const R)
  have hvtime : ∀ y, ContinuousOn (fun t => v t y) (Icc a b) :=
    fun y t ht => (hvt t ht y).continuousAt.continuousWithinAt
  have hvspace : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t) :=
    fun t ht => hχ.contMDiff.comp ((hFs t ht).div_const R)
  have hYtime : ∀ y, ContinuousOn (fun t => Y t y) (Icc a b) :=
    fun y t ht => (htime t ht y).continuousAt.continuousWithinAt
  have hYm : Measurable (fun z : Icc a b × M => Y z.1.val z.2) := by
    change Measurable (Function.uncurry (fun (t : Icc a b) y => Y t.val y))
    apply measurable_uncurry_of_continuous_of_measurable
    · intro y
      exact (hYtime y).comp_continuous continuous_subtype_val (fun t => t.property)
    · intro t
      exact (hspace t.val t.property).continuous.measurable
  have hFm : Measurable (fun z : Icc a b × M => F z.1.val z.2) := by
    change Measurable (Function.uncurry (fun (t : Icc a b) y => F t.val y))
    apply measurable_uncurry_of_continuous_of_measurable
    · intro y
      exact (hFt y).comp_continuous continuous_subtype_val (fun t => t.property)
    · intro t
      exact (hFs t.val t.property).continuous.measurable
  have hvm : Measurable (fun z : Icc a b × M => v z.1.val z.2) :=
    hχ.continuous.measurable.comp (hFm.div_const R)
  have hFe := measurable_gradient_energy_on_closed_band hmetric F hFt hFs
  have hplus := measurable_gradient_energy_on_closed_band hmetric
    (fun t y => Y t y+v t y) (fun y => (hYtime y).add (hvtime y))
    (fun t ht => (hspace t ht).add (hvspace t ht))
  have hminus := measurable_gradient_energy_on_closed_band hmetric
    (fun t y => Y t y-v t y) (fun y => (hYtime y).sub (hvtime y))
    (fun t ht => (hspace t ht).sub (hvspace t ht))
  have hpair : Measurable (fun z : Icc a b × M =>
      (G z.1.val).inner z.2 (gradientFun (G z.1.val) (Y z.1.val) z.2)
        (gradientFun (G z.1.val) (v z.1.val) z.2)) := by
    convert ((hplus.sub hminus).div_const 4) using 1
    ext z
    have hp := four_mul_inner_gradient_eq_normGradSq_add_sub (G z.1.val)
      ((hspace z.1.val z.1.property).mdifferentiable (by simp) z.2)
      ((hvspace z.1.val z.1.property).mdifferentiable (by simp) z.2)
    change 4*(G z.1.val).inner z.2 (gradientFun _ _ _) (gradientFun _ _ _) = _ at hp
    simp only [Pi.sub_apply]
    linarith only [hp]
  have hd₁ := (hχ.continuous_deriv (by simp)).measurable.comp (hFm.div_const R)
  have hd₂ := ((contDiff_infty_iff_deriv.mp hχ).2.continuous_deriv (by simp)).measurable.comp
    (hFm.div_const R)
  have hcutres : Measurable (fun z : Icc a b × M =>
      derivWithin (fun t => v t z.2) (Icc a b) z.1.val-
        laplacian (LeviCivita (G z.1.val)) (G z.1.val) (v z.1.val) z.2) := by
    convert (((hd₁.const_mul (-(2/Q))).div_const R).sub
      ((hd₂.div_const (R ^ 2)).mul hFe)) using 1
    ext z
    rw [(hvt _ z.1.property z.2).hasDerivAt.hasDerivWithinAt.derivWithin (hJ _ z.1.property)]
    exact (regularitySpatialCutoff_formulas hn hdim hQ (z.1.property.2.trans_lt hb) hχ R z.2).2
  have hproductres : Measurable (fun z : Icc a b × M =>
      derivWithin (fun t => Y t z.2*v t z.2) (Icc a b) z.1.val-
        laplacian (LeviCivita (G z.1.val)) (G z.1.val)
          (fun y => Y z.1.val y*v z.1.val y) z.2) := by
    convert (((hvm.mul hres).add (hYm.mul hcutres)).sub (hpair.const_mul 2)) using 1
    ext z
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    have htp : DifferentiableAt ℝ (fun t => Y t z.2*v t z.2) z.1.val :=
      (htime _ z.1.property z.2).mul (hvt _ z.1.property z.2)
    rw [htp.hasDerivAt.hasDerivWithinAt.derivWithin (hJ _ z.1.property),
      (htime _ z.1.property z.2).hasDerivAt.hasDerivWithinAt.derivWithin (hJ _ z.1.property),
      (hvt _ z.1.property z.2).hasDerivAt.hasDerivWithinAt.derivWithin (hJ _ z.1.property)]
    exact (regularity_spatial_cutoff_product_residual hn hdim hχ hQ
      (z.1.property.2.trans_lt hb) R Y z.2 (hspace _ z.1.property)
      (htime _ z.1.property z.2))
  have hprodEnergy := measurable_gradient_energy_on_closed_band hmetric
    (fun t y => Y t y*v t y) (fun y => (hYtime y).mul (hvtime y))
    (fun t ht => (hspace t ht).mul (hvspace t ht))
  exact hproductres.abs.add ((hprodEnergy.sub measurable_const).abs)

end RicciFlow.VolumeDichotomy
