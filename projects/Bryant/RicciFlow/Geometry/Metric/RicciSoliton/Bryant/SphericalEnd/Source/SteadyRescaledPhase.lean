/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyBlowdownGaussian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyPhysicalHeight

/-! # Gaussian conditional height increments on the actual rescaled pointed pair

The comparison here uses the original two-time kernel of the rescaled
pointed support, with arbitrary moving terminal points and earlier centers.
-/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler Topology
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd
universe u v
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates M F) (hI : Iio (0 : ℝ) ⊆ I)

/-- The stationary source coordinates on their full negative time domain. -/
abbrev negativeCoordinates : SliceCoordinates M (F.restrict hI) := fun t => e ⟨t,hI t.property⟩

variable (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l]
local notation "R" => F.rescaledPointedPair b p l

/-- Exact pushforward of an actual transition row to physical stationary
coordinates, with both physical endpoint times explicitly retained. -/
theorem map_steadyPoint_kernel {s t : (R).times} (hst : s < t) (hb : (b : ℝ) ≤ 0)
    (x : (R).flow.Slice t) :
    let v := F.pointedPhysicalTime b p l s
    let w := F.pointedPhysicalTime b p l t
    let w' : Iio (0 : ℝ) :=
      ⟨w,(show (w:ℝ) < b from F.pointedPhysicalTime_lt_pole b p l t).trans_le hb⟩
    let v' : Iio (w':ℝ) := ⟨v,MetricFlow.parabolicPreTime_lt_iff.mpr hst⟩
    ((R).flow.kernel s t hst.le x).map (steadyPoint e b p l s) =
      (backwardProbabilityIn (negativeCoordinates F e hI) w' (steadyPoint e b p l t x) v' :
        Measure M) := by
  let m := (R).flow.kernel s t hst.le x
  let v := F.pointedPhysicalTime b p l s
  let w := F.pointedPhysicalTime b p l t
  have hm := F.map_pointedPhysicalPoint_kernel b p l hst.le x
  change m.map ((e v).symm ∘ F.pointedPhysicalPoint b p l s) =
    ((F.kernel v w (F.pointedPhysicalTime_le b p l hst.le)
      (e w ((e w).symm (F.pointedPhysicalPoint b p l t x)))).map (e v).symm)
  rw [← Measure.map_map (e v).symm.continuous.measurable
      (F.measurable_pointedPhysicalPoint b p l s),
    (e w).apply_symm_apply]
  exact congrArg (Measure.map (e v).symm) hm

/-- Transport of a scalar-controlled Gaussian phase estimate from the physical
heat kernels to the time and length scales of a pointed support pair. -/
theorem rescaled_pointed_phase_of_physical_rows
    (f : M → ℝ) (hf : Continuous f) {E : ℝ} (Rsc : M → ℝ) (hR : ∀ q, Rsc q ∈ Icc 0 E)
    (hrows : ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : M) (a : ℝ),
      let τ := (t : ℝ) - s
      ‖(∫ y, Complex.exp ((a * (f y - f q - E * τ) : ℝ) * Complex.I)
          ∂(backwardProbabilityIn (negativeCoordinates F e hI) t q s : Measure M)) -
        (Real.exp (-(a ^ 2) * E * τ) : ℂ)‖ ≤ 2 * a ^ 2 * Real.log (1 + τ / 2 * Rsc q))
    (hb : (b : ℝ) ≤ 0) {s t : (R).times} (hst : s < t)
    (x : (R).flow.Slice t) (C θ : ℝ) :
    let Δ := (t:ℝ)-s
    let Hs := fun y => (l : ℝ)*f (steadyPoint e b p l s y)
    let Ht := (l : ℝ)*f (steadyPoint e b p l t x)
    ‖(∫ y, Complex.exp ((θ*(Hs y-C) : ℝ) * Complex.I) ∂((R).flow.kernel s t hst.le x)) -
        (Real.exp (-(θ^2)*E*Δ) : ℂ) * Complex.exp ((θ*(Ht-C+E*Δ/(l:ℝ)) : ℝ)*Complex.I)‖ ≤
      (4*θ^2*Real.sqrt (Δ*E/2))*(l:ℝ) := by
  let v := F.pointedPhysicalTime b p l s
  let w := F.pointedPhysicalTime b p l t
  let w' : Iio (0 : ℝ) :=
      ⟨w,(show (w:ℝ) < b from F.pointedPhysicalTime_lt_pole b p l t).trans_le hb⟩
  let v' : Iio (w':ℝ) := ⟨v,MetricFlow.parabolicPreTime_lt_iff.mpr hst⟩
  let q := steadyPoint e b p l t x
  let τ := (w:ℝ)-v
  let Δ := (t:ℝ)-s
  let μ := (backwardProbabilityIn (negativeCoordinates F e hI) w' q v' : Measure M)
  let ν := (R).flow.kernel s t hst.le x
  let h := fun y : M => (θ*(l:ℝ))*(f y-f q-E*τ)
  let c := θ*((l:ℝ)*f q-C+E*Δ/(l:ℝ))
  let Z := ∫ y, Complex.exp ((h y : ℂ)*Complex.I) ∂μ
  let K := Complex.exp ((c:ℂ)*Complex.I)
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
  have htime : τ = Δ / (l:ℝ)^2 := by
    change (↑t - -((l:ℝ)^2 * b))/(l:ℝ)^2 - (↑s - -((l:ℝ)^2 * b))/(l:ℝ)^2 = _
    dsimp only [Δ]
    ring
  have hscale : (l:ℝ)^2*τ = Δ := by rw [htime]; field_simp
  have hphase (y : M) : θ*((l:ℝ)*f y-C) = c + h y := by
    dsimp only [c,h]
    rw [htime]
    field_simp [hl]
    ring
  have hmap : ν.map (steadyPoint e b p l s) = μ := map_steadyPoint_kernel F e hI b p l hst hb x
  have hm : Measurable (steadyPoint e b p l s) :=
    (e v).symm.continuous.measurable.comp (F.measurable_pointedPhysicalPoint b p l s)
  let Ψ := fun y : M => Complex.exp ((θ*((l:ℝ)*f y-C) : ℝ)*Complex.I)
  have hΨ : Continuous Ψ := by dsimp only [Ψ]; fun_prop
  have hrow : (∫ y, Ψ (steadyPoint e b p l s y) ∂ν) = K*Z := by
    rw [← integral_map hm.aemeasurable hΨ.aestronglyMeasurable,hmap]
    change (∫ y, Complex.exp ((θ*((l:ℝ)*f y-C) : ℝ)*Complex.I) ∂μ) = _
    simp_rw [hphase,Complex.ofReal_add,add_mul,Complex.exp_add]
    exact integral_const_mul _ _
  have hgauss := hrows w' v' q (θ*(l:ℝ))
  have heq : -(θ*(l:ℝ))^2*E*τ = -(θ^2)*E*Δ := by rw [← hscale]; ring
  change ‖Z - (Real.exp (-(θ*(l:ℝ))^2*E*τ) : ℂ)‖ ≤
    2*(θ*(l:ℝ))^2*Real.log (1+τ/2*Rsc q) at hgauss
  rw [heq] at hgauss
  have hh := hgauss.trans (gaussian_error_le_linear l.coe_nonneg (sub_nonneg.mpr v'.property.le)
    (hR q).1 (hR q).2 hscale.le θ)
  change ‖(∫ y, Ψ (steadyPoint e b p l s y) ∂ν) - (Real.exp (-(θ^2)*E*Δ):ℂ)*K‖ ≤ _
  rw [hrow,mul_comm (Real.exp (-(θ^2)*E*Δ):ℂ) K,← mul_sub,norm_mul]
  simpa only [K,Complex.norm_exp_ofReal_mul_I,one_mul] using hh

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

/-- The oscillatory row integral on the rescaled pointed support is close
to its Gaussian amplitude times the explicit terminal height phase. The
earlier centering is arbitrary, including a center independently chosen
at the earlier slice. All constants are uniform in the terminal point. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.rescaled_pointed_phase_error_le
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ y, hamiltonEnergy g f y = E)
    (hb : (b : ℝ) ≤ 0) {s t : (R).times} (hst : s < t)
    (x : (R).flow.Slice t) (C θ : ℝ) :
    let Δ := (t:ℝ)-s
    let Hs := fun y => (l : ℝ)*f (steadyPoint e b p l s y)
    let Ht := (l : ℝ)*f (steadyPoint e b p l t x)
    ‖(∫ y, Complex.exp ((θ*(Hs y-C) : ℝ) * Complex.I) ∂((R).flow.kernel s t hst.le x)) -
        (Real.exp (-(θ^2)*E*Δ) : ℂ) * Complex.exp ((θ*(Ht-C+E*Δ/(l:ℝ)) : ℝ)*Complex.I)‖ ≤
      (4*θ^2*Real.sqrt (Δ*E/2))*(l:ℝ) := by
  apply rescaled_pointed_phase_of_physical_rows F e hI b p l f f.contMDiff.continuous
    (metricScalarAt g) _ (S.norm_gaussian_height_increment_le he hE) hb hst x C θ
  intro q
  refine ⟨S.scalar_nonneg q,?_⟩
  rw [← hE q]
  exact le_add_of_nonneg_right (metric_inner_self_nonneg g q _)

/-- Conditional phases on the actual rescaled pointed-pair kernels, with
arbitrary earlier centering points, arbitrary terminal points, and fixed
rescaled time separation. The phase retains the physical drift term.
Taking θ=1/√E gives unit-normalized height for positive Hamilton energy. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.tendsto_rescaled_pointed_centered_phase
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ y, hamiltonEnergy g f y = E) (hb : (b : ℝ) ≤ 0)
    {ι : Type*} {L : Filter ι} (scale : ι → ℝ≥0) [∀ i, NeZero (scale i)]
    (hscale : Tendsto (fun i => (scale i : ℝ)) L (𝓝 0)) {s t : ℝ} (hst : s < t)
    (hs : ∀ i, s ∈ (F.rescaledPointedPair b p (scale i)).times)
    (ht : ∀ i, t ∈ (F.rescaledPointedPair b p (scale i)).times)
    (o : ∀ i, (F.rescaledPointedPair b p (scale i)).flow.Slice ⟨s, hs i⟩)
    (x : ∀ i, (F.rescaledPointedPair b p (scale i)).flow.Slice ⟨t, ht i⟩) (θ : ℝ) :
    let hs' := fun i y => (scale i : ℝ)*f (steadyPoint e b p (scale i) ⟨s, hs i⟩ y)
    let ht' := fun i => (scale i : ℝ)*f (steadyPoint e b p (scale i) ⟨t, ht i⟩ (x i))
    Tendsto (fun i =>
      (∫ y, Complex.exp ((θ*(hs' i y - hs' i (o i)) : ℝ)*Complex.I)
        ∂((F.rescaledPointedPair b p (scale i)).flow.kernel ⟨s, hs i⟩ ⟨t, ht i⟩ hst.le (x i))) -
      (Real.exp (-(θ^2)*E*(t-s)) : ℂ) * Complex.exp
        ((θ*(ht' i - hs' i (o i) + E*(t-s)/(scale i:ℝ)) : ℝ)*Complex.I)) L (𝓝 0) := by
  dsimp only
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun i =>
    S.rescaled_pointed_phase_error_le F e hI b p (scale i) he hE hb
      (s := ⟨s, hs i⟩) (t := ⟨t, ht i⟩) hst (x i)
      ((scale i:ℝ) * f (steadyPoint e b p (scale i) ⟨s, hs i⟩ (o i))) θ)
  simpa only [mul_zero] using hscale.const_mul (4*θ^2*Real.sqrt ((t-s)*E/2))

end BryantBlueprint.SphericalEnd
