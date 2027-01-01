/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy
import HarmonicMaps.Geometry.Riemannian.UniformOpenNormalWindow
import HarmonicMaps.Analysis.Sobolev.IntrinsicCenterEnergy

/-!
# Uniform corrected energy for maps on original open sources

The same ambient normal radius controls actual local-source maps. The budget
is the original B2(p) energy, expressed using ambient volume and the scalar
energy density extended by zero; the map itself is not extended.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Actual stationary H1 maps on an original open source have corrected
energy monotone up to the same ambient uniform radius, including the endpoint. -/
theorem monotoneOn_correctedIntrinsicDirichletEnergy_restrictOpen_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)},
      IsIntrinsicDomainStationary hu → ∀ y : U,
      (y : M) ∈ riemannianBallOf g p (3 / 2) →
      MonotoneOn (correctedIntrinsicDirichletEnergy hu y K) (Ioc 0 ρ) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu hs y hy
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := NormalCoordinates.squaredDistance_potential_restrictOpen_on_uniform_ball
    g p U hU hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  have hp := hgeo.2.2 y hy
  apply (hs.monotoneOn_correctedIntrinsicDirichletEnergy y hp.1 hp.2.1
    (fun q hq => (hp.2.2 q hq).1) (fun q hq => (hp.2.2 q hq).2)).mono
  intro r hr
  exact ⟨hr.1, by linarith [hr.2, hgeo.1]⟩

/-- The original ambient B2(p) energy gives the uniform budget for a map
which is defined only on its open source. -/
theorem correctedIntrinsicDirichletEnergy_restrictOpen_le_uniform_budget
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)},
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ x in riemannianBallOf g p 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) x
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
      ∀ y : U, (y : M) ∈ riemannianBallOf g p (3 / 2) →
      ∀ r : ℝ, 0 < r → r ≤ ρ → correctedIntrinsicDirichletEnergy hu y K r ≤
        Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
          ρ ^ (2 - (Module.finrank ℝ E : ℝ)) * Λ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu hs Λ henergy y hy r hr hrρ
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  have hmono := monotoneOn_correctedIntrinsicDirichletEnergy_restrictOpen_on_uniform_ball
    g p U hU hK hι hinj hsec hs y hy
  apply (hmono ⟨hr, hrρ⟩ ⟨hgeo.1, le_rfl⟩ hrρ).trans
  have hsub : riemannianBallOf (g.restrictOpen U) y ρ ⊆
      (Subtype.val : U → M) ⁻¹' riemannianBallOf g p 2 := by
    intro q hq
    apply (hgeo.2.2 y hy).1
    exact ((riemannianEDistOf_le_restrictOpen g U y q).trans_lt hq).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith [hgeo.1] : ρ ≤ 4 * ρ))
  have hB2 : MeasurableSet (riemannianBallOf g p 2) :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  have henergyU : (∫ x : U in (Subtype.val : U → M) ⁻¹' riemannianBallOf g p 2,
      weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤ Λ := by
    have heq := setIntegral_restrictOpen g U hB2 hU
      ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0)
    simp only [Subtype.val_injective.extend_apply] at heq
    rw [heq]
    exact henergy
  have hi := setIntegral_mono_set (integrable_weakIntrinsicEnergyDensity hu).integrableOn
    (Eventually.of_forall fun x => weakIntrinsicEnergyDensity_nonneg hu x)
    (Eventually.of_forall fun x hx => hsub hx)
  have hb := (regularizedIntrinsicDirichletEnergy_le_scaled_energy hu y hgeo.1.le).trans
    (mul_le_mul_of_nonneg_left (hi.trans henergyU)
      (Real.rpow_nonneg hgeo.1.le (2 - (Module.finrank ℝ E : ℝ))))
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by ring)

/-- The adjacent-drop comparison for a map on the original open source,
including the ambient uniform endpoint and the exact curvature loss. -/
theorem correctedIntrinsicDirichletEnergy_restrictOpen_inner_drop_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hm : 0 < Module.finrank ℝ E) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)},
      IsIntrinsicDomainStationary hu → ∀ y : U,
      (y : M) ∈ riemannianBallOf g p (3 / 2) →
      ∀ {s r R B : ℝ}, 0 < s → s ≤ r → r < R → R ≤ ρ →
      correctedIntrinsicDirichletEnergy hu y K R ≤ B →
      let m := (Module.finrank ℝ E : ℝ)
      correctedIntrinsicDirichletEnergy hu y K r -
          correctedIntrinsicDirichletEnergy hu y K s ≤
        (s ^ (-m) - r ^ (-m)) / (r ^ (-m) - R ^ (-m)) *
          (correctedIntrinsicDirichletEnergy hu y K R -
            correctedIntrinsicDirichletEnergy hu y K r) +
          ((m + 2) * K ^ 2) * B * (r ^ 2 - s ^ 2) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu hs y hy s r R B hs0 hsr hrR hRρ hB
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := NormalCoordinates.squaredDistance_potential_restrictOpen_on_uniform_ball
    g p U hU hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  have hp := hgeo.2.2 y hy
  exact hs.correctedIntrinsicDirichletEnergy_inner_drop_le_outer_drop y hp.1 hp.2.1
    (fun q hq => (hp.2.2 q hq).1) (fun q hq => (hp.2.2 q hq).2) hm
    hs0 hsr hrR (by linarith [hgeo.1]) hB

/-- The original open-source radial energy is controlled by the corrected
 dyadic drop on the same ambient uniform window, including its endpoint. -/
theorem scaled_intrinsicRadialEnergy_restrictOpen_le_dyadic_drop_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hm : 0 < Module.finrank ℝ E) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun x => u x a)},
      IsIntrinsicDomainStationary hu → ∀ y : U,
      (y : M) ∈ riemannianBallOf g p (3 / 2) →
      ∀ r : ℝ, 0 < r → 2 * r ≤ ρ →
      let m := (Module.finrank ℝ E : ℝ)
      r ^ (-m) * intrinsicRadialEnergy hu y r ≤
        (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
          (correctedIntrinsicDirichletEnergy hu y K (2 * r) -
            correctedIntrinsicDirichletEnergy hu y K r) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu hs y hy r hr hrρ
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := NormalCoordinates.squaredDistance_potential_restrictOpen_on_uniform_ball
    g p U hU hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  have hp := hgeo.2.2 y hy
  exact hs.scaled_intrinsicRadialEnergy_le_dyadic_drop y hp.1 hp.2.1
    (fun q hq => (hp.2.2 q hq).1) (fun q hq => (hp.2.2 q hq).2)
    hm hr (by linarith [hgeo.1])


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

section OriginalOpenSource

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Original-source pinching transfers between nearby ambient centers in the
same uniform geometric window. The original B2 energy determines the budget
before the centers and query radii. The outer baseline remains at the original
center and radius 8t. No map, gradient, or metric is extended. -/
theorem correctedIntrinsicDirichletEnergy_restrictOpen_drop_near_center_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun z => u z a)},
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ z in riemannianBallOf g p 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) z
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
      let M₀ := Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
        ρ ^ (2 - (Module.finrank ℝ E : ℝ)) * Λ
      ∀ x y : U, (x : M) ∈ riemannianBallOf g p (3 / 2) →
        (y : M) ∈ riemannianBallOf g p (3 / 2) →
      ∀ q t κ ζ : ℝ, 0 < q → q ≤ t → 8 * t ≤ ρ → 0 ≤ κ → κ ≤ 1 →
        riemannianEDistOf g x.val y.val ≤ ENNReal.ofReal (κ * q) →
        correctedIntrinsicDirichletEnergy hu x K (8 * t) -
          correctedIntrinsicDirichletEnergy hu x K q ≤ ζ →
        0 ≤ correctedIntrinsicDirichletEnergy hu y K (2 * t) -
          correctedIntrinsicDirichletEnergy hu y K q ∧
        correctedIntrinsicDirichletEnergy hu y K (2 * t) -
          correctedIntrinsicDirichletEnergy hu y K q ≤
            ζ + (4 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - 1) * M₀ * κ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro n u hu hs Λ henergy x y hx hy q t κ ζ hq hqt htρ hκ0 hκ1 hxy hpinch
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let M₀ := Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
    ρ ^ (2 - (Module.finrank ℝ E : ℝ)) * Λ
  have ht : 0 < t := hq.trans_le hqt
  have hκq : κ * q ≤ q := by nlinarith only [hκ1, hq]
  have hgeo := NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  have hball : riemannianBallOf g x.val (4 * ρ) ⊆ U :=
    ((hgeo.2.2 x.val hx).1).trans hU
  have hyball : y.val ∈ riemannianBallOf g x.val (4 * ρ) := by
    apply hxy.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) hgeo.1)).mpr
    linarith [hgeo.1]
  have hdist := Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_mem_ball
    g U x y hball hyball
  have hxyU : riemannianEDistOf (g.restrictOpen U) x y ≤ ENNReal.ofReal (κ * q) := by
    rw [hdist]
    exact hxy
  have hmonox := monotoneOn_correctedIntrinsicDirichletEnergy_restrictOpen_on_uniform_ball
    g p U hU hK hι hinj hsec hs x hx
  have hmonoy := monotoneOn_correctedIntrinsicDirichletEnergy_restrictOpen_on_uniform_ball
    g p U hU hK hι hinj hsec hs y hy
  have hmonox8 : MonotoneOn (correctedIntrinsicDirichletEnergy hu x K) (Ioc 0 (8 * t)) :=
    hmonox.mono (fun r hr => ⟨hr.1, hr.2.trans htρ⟩)
  have hbudget : correctedIntrinsicDirichletEnergy hu x K (8 * t) ≤ M₀ :=
    correctedIntrinsicDirichletEnergy_restrictOpen_le_uniform_budget
      g p U hU hK hι hinj hsec hs henergy x hx (8 * t) (by positivity) htρ
  have hupper := correctedIntrinsicDirichletEnergy_drop_near_center_le
    hu x y K hq hqt hκ0 hκ1 hxyU hmonox8 hbudget hpinch
  refine ⟨?_, hupper⟩
  exact sub_nonneg.mpr (hmonoy ⟨hq, by linarith⟩
    ⟨by positivity, by linarith⟩ (by linarith))

end OriginalOpenSource

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
