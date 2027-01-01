/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.UniformOpenIntrinsicEnergy
import HarmonicMaps.Analysis.Sobolev.UniformOpenMovingCenterEnergy

/-! # Corrected spatial drops on the original open source

Source: Chow--Jiang--Naber, Chapter4,
`e:regularized_energy:spatial_direction_drop` and
`e:regularized_energy:normalized_spatial_drop`, V162.
The map is defined only on its original open source. Ambient field restriction
and metric-volume transport are proved. Normal-coordinate Euclidean weak
derivatives and the orthonormal Lebesgue Jacobian remain separate obligations.
-/
noncomputable section
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Geometry.Riemannian NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original-support normalized spatial energy is controlled by two actual
dyadic corrected-energy drops and the explicit quartic curvature error. -/
theorem exists_uniform_normal_chart_directional_drop_restrictOpen
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hm : 0 < Module.finrank ℝ E)
    (x : U) (hx : x.val ∈ riemannianBallOf g p (3 / 2)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Φ.target = riemannianBallOf g x (2 * ρ) ∧ Φ.toFun = framedExpMap g x ∧
      (∀ q ∈ riemannianBallOf g x (2 * ρ),
        ‖Φ.symm q‖ = (riemannianEDistOf g x q).toReal) ∧
      ∀ y : U, y.val ∈ riemannianBallOf g p (3 / 2) → ∀ (n : ℕ) (u : U → Fin n → ℝ)
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        IsIntrinsicDomainStationary hu → ∀ Λ : ℝ,
        (∫ q in riemannianBallOf g p 2,
          ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
        ∀ r : ℝ, 0 < r → 4 * r ≤ ρ → (riemannianEDistOf g x y).toReal ≤ r →
        ∀ S, MeasurableSet S → S ⊆ riemannianBallOf g x r →
        let m := (Module.finrank ℝ E : ℝ)
        let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
        let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
        IntegrableOn ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) S
          (riemannianVolumeMeasure I M g) ∧
        r ^ (-m) * (∫ q in S, ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) q
          ∂riemannianVolumeMeasure I M g) ≤
          (m / (1 - (2 : ℝ) ^ (-m))) *
            ((correctedIntrinsicDirichletEnergy hu x K (2 * r) -
              correctedIntrinsicDirichletEnergy hu x K r) +
              (2 : ℝ) ^ m * (correctedIntrinsicDirichletEnergy hu y K (4 * r) -
                correctedIntrinsicDirichletEnergy hu y K (2 * r))) +
            (8 / 3 : ℝ) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) *
              M₀ * K ^ 4 * r ^ 4 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, _, hgeom⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm, hE⟩ :=
    exists_uniform_normal_chart_directional_energy_restrictOpen g p U hU hK hι hinj hsec x hx
  refine ⟨Φ, hsrc, htgt, hΦ, hnorm, ?_⟩
  intro y hy n u hu h Λ henergy r hr hrρ hxy S hS hSr
  let m := (Module.finrank ℝ E : ℝ)
  let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
  have hm' : 0 < m := by dsimp only [m]; exact_mod_cast hm
  have hrwin : r < ρ := by linarith
  obtain ⟨hI, hIbound⟩ := hE y hy n u hu r hrwin hxy S hS hSr
  refine ⟨hI, ?_⟩
  have hX := scaled_intrinsicRadialEnergy_restrictOpen_le_dyadic_drop_on_uniform_ball
    g p U hU hK hι hinj hsec hm h x hx r hr (by linarith : 2 * r ≤ ρ)
  have hY := scaled_intrinsicRadialEnergy_restrictOpen_le_dyadic_drop_on_uniform_ball
    g p U hU hK hι hinj hsec hm h y hy (2 * r) (by positivity) (by linarith : 2 * (2 * r) ≤ ρ)
  change r ^ (-m) * intrinsicRadialEnergy hu x r ≤ _ at hX
  change (2 * r) ^ (-m) * intrinsicRadialEnergy hu y (2 * r) ≤ _ at hY
  have h2pow : (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hyfactor : (2 : ℝ) ^ m * ((2 * r) ^ (-m) * intrinsicRadialEnergy hu y (2 * r)) =
      r ^ (-m) * intrinsicRadialEnergy hu y (2 * r) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    calc
      _ = ((2 : ℝ) ^ m * (2 : ℝ) ^ (-m)) *
          (r ^ (-m) * intrinsicRadialEnergy hu y (2 * r)) := by ring
      _ = _ := by rw [h2pow, one_mul]
  have hY' := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (2 : ℝ) ^ m)
  rw [hyfactor] at hY'
  have hballU : riemannianBallOf g x.val r ⊆ U := by
    intro q hq
    exact hU ((hgeom x hx).1 (hq.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith : r ≤ 4 * ρ))))
  have hA : MeasurableSet (riemannianBallOf g x.val r) :=
    (isOpen_lt (continuous_riemannianEDist g x.val) continuous_const).measurableSet
  have hiU : IntegrableOn (fun q : U => ((Subtype.val : U → M).extend
      (weakIntrinsicEnergyDensity hu) 0) q.val)
      ((Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r)
      (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
    simpa only [Subtype.val_injective.extend_apply] using!
      (integrable_weakIntrinsicEnergyDensity hu).integrableOn
        (s := (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r)
  have hi := (integrableOn_restrictOpen_iff g U hA hballU
    ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0)).mp hiU
  have hn (q : M) : 0 ≤ ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q := by
    by_cases hq : ∃ z : U, z.val = q
    · obtain ⟨z, rfl⟩ := hq
      simpa only [Subtype.val_injective.extend_apply] using weakIntrinsicEnergyDensity_nonneg hu z
    · simp only [Function.extend_apply' _ _ _ hq, Pi.zero_apply, le_refl]
  have hset := setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall fun q hq => hSr hq)
  have hball := scaled_energy_ball_restrictOpen_le_correctedIntrinsicDirichletEnergy_double
    g U x K hr hballU hu
  have hbudget := correctedIntrinsicDirichletEnergy_restrictOpen_le_uniform_budget
    g p U hU hK hι hinj hsec h henergy x hx (2 * r) (by positivity)
      (by linarith : 2 * r ≤ ρ)
  have hSE : r ^ (2 - m) * (∫ q in S,
      ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
      ∂riemannianVolumeMeasure I M g) ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (m - 2) * M₀ := by
    exact (mul_le_mul_of_nonneg_left hset (Real.rpow_nonneg hr.le _)).trans
      (hball.trans (mul_le_mul_of_nonneg_left hbudget (by positivity)))
  have hpower : r ^ (-m) * r ^ 6 = r ^ 4 * r ^ (2 - m) := by
    rw [← Real.rpow_natCast r 6, ← Real.rpow_natCast r 4,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  have herror := mul_le_mul_of_nonneg_left hSE
    (by positivity : 0 ≤ 2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 4)
  have hfinal := mul_le_mul_of_nonneg_left hIbound (Real.rpow_nonneg hr.le (-m))
  change r ^ (-m) * _ ≤ _
  have herrrewrite : r ^ (-m) * (2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 6 *
      ∫ q in S, ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
            ∂riemannianVolumeMeasure I M g) =
      2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 4 * (r ^ (2 - m) *
        ∫ q in S, ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
            ∂riemannianVolumeMeasure I M g) := by
    calc
      _ = 2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * (r ^ (-m) * r ^ 6) *
          ∫ q in S, ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
            ∂riemannianVolumeMeasure I M g := by ring
      _ = _ := by rw [hpower]; ring
  rw [mul_add, mul_add, herrrewrite] at hfinal
  have h4r : 2 * (2 * r) = 4 * r := by ring
  rw [h4r] at hY'
  change r ^ (-m) * _ ≤ _ at hfinal
  change r ^ (-m) * _ ≤ _
  calc
    _ ≤ 4 * (r ^ (-m) * intrinsicRadialEnergy hu x r) +
        4 * (r ^ (-m) * intrinsicRadialEnergy hu y (2 * r)) +
        2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 4 * (r ^ (2 - m) *
          ∫ q in S, ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
            ∂riemannianVolumeMeasure I M g) := by
      convert hfinal using 1
      ring
    _ ≤ 4 * ((m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
        (correctedIntrinsicDirichletEnergy hu x K (2 * r) -
          correctedIntrinsicDirichletEnergy hu x K r)) +
        4 * ((2 : ℝ) ^ m * ((m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
          (correctedIntrinsicDirichletEnergy hu y K (4 * r) -
            correctedIntrinsicDirichletEnergy hu y K (2 * r)))) +
        2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 4 *
          ((4 / 3 : ℝ) * (2 : ℝ) ^ (m - 2) * M₀) := by
      gcongr
    _ = _ := by
      dsimp only [m, M₀, ρ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring


/-- Separation normalizes the initial logarithmic vector. Its exponential
pushforward is not asserted to have pointwise unit metric length. -/
theorem exists_uniform_normal_chart_normalized_directional_drop_restrictOpen
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hm : 0 < Module.finrank ℝ E)
    (x : U) (hx : x.val ∈ riemannianBallOf g p (3 / 2)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Φ.target = riemannianBallOf g x (2 * ρ) ∧ Φ.toFun = framedExpMap g x ∧
      (∀ q ∈ riemannianBallOf g x (2 * ρ),
        ‖Φ.symm q‖ = (riemannianEDistOf g x q).toReal) ∧
      ∀ y : U, y.val ∈ riemannianBallOf g p (3 / 2) → ∀ (n : ℕ) (u : U → Fin n → ℝ)
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        IsIntrinsicDomainStationary hu → ∀ Λ : ℝ,
        (∫ q in riemannianBallOf g p 2,
          ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
        ∀ r : ℝ, 0 < r → 4 * r ≤ ρ → (riemannianEDistOf g x y).toReal ≤ r →
        ∀ τ : ℝ, 0 < τ → τ * r ≤ (riemannianEDistOf g x y).toReal →
        ∀ S, MeasurableSet S → S ⊆ riemannianBallOf g x r →
        let m := (Module.finrank ℝ E : ℝ)
        let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
        let d := (riemannianEDistOf g x y).toReal
        let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => d⁻¹ • Φ.symm y)
        ‖d⁻¹ • Φ.symm y‖ = 1 ∧
        IntegrableOn ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) S
          (riemannianVolumeMeasure I M g) ∧
        r ^ (2 - m) * (∫ q in S, ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) q
          ∂riemannianVolumeMeasure I M g) ≤
          (τ ^ 2)⁻¹ * ((m / (1 - (2 : ℝ) ^ (-m))) *
            ((correctedIntrinsicDirichletEnergy hu x K (2 * r) -
              correctedIntrinsicDirichletEnergy hu x K r) +
              (2 : ℝ) ^ m * (correctedIntrinsicDirichletEnergy hu y K (4 * r) -
                correctedIntrinsicDirichletEnergy hu y K (2 * r))) +
            (8 / 3 : ℝ) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) *
              M₀ * K ^ 4 * r ^ 4) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm, hE⟩ :=
    exists_uniform_normal_chart_directional_drop_restrictOpen g p U hU hK hι hinj hsec hm x hx
  refine ⟨Φ, hsrc, htgt, hΦ, hnorm, ?_⟩
  intro y hy n u hu h Λ henergy r hr hrρ hxy τ hτ hsep S hS hSr
  obtain ⟨hI, hB⟩ := hE y hy n u hu h Λ henergy r hr hrρ hxy S hS hSr
  let d := (riemannianEDistOf g x y).toReal
  have hd : 0 < d := (mul_pos hτ hr).trans_le hsep
  have hyt : y.val ∈ riemannianBallOf g x (2 * ρ) := by
    apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g x y)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * ρ)]
    linarith
  have hn : ‖d⁻¹ • Φ.symm y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hnorm y hyt]
    exact inv_mul_cancel₀ hd.ne'
  refine ⟨hn, ?_⟩
  let X := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
  have hgeo := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  have hSU : S ⊆ U := by
    intro q hq
    exact hU ((hgeo.2.2 x hx).1 ((hSr hq).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith : r ≤ 4 * ρ))))
  have hN := scaled_directional_energy_normalize_restrictOpen_le g U X hS hSU
    hu hI hr hτ hsep hB
  have heq : _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => d⁻¹ • Φ.symm y) =
      fun q => d⁻¹ • X q := by
    funext q
    exact _root_.VectorField.mpullback_const_smul_apply
  change IntegrableOn ((Subtype.val : U → M).extend
    (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U
      (_root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => d⁻¹ • Φ.symm y)))) 0) S
      (riemannianVolumeMeasure I M g) ∧ _
  rw [heq]
  exact hN



end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
