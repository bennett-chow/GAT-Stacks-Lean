/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicEnergyDrop
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-! # Corrected intrinsic energy on one uniform geometric window

Source: Chow--Jiang--Naber, Chapter4, `l:regularized_energy:curved_drops`
and `e:regularized_energy:curved_uniform_budget`, V155. These APIs use global
intrinsic H1 witnesses; identification for maps defined only on the original
source ball is a separate obligation.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- The same explicit geometric radius gives corrected-energy monotonicity at
all interior centers, including its outer endpoint. -/
theorem IsIntrinsicDomainStationary.monotoneOn_correctedIntrinsicDirichletEnergy_on_uniform_ball
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ Geometry.Riemannian.framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ y ∈ riemannianBallOf g p (3 / 2),
      MonotoneOn (correctedIntrinsicDirichletEnergy hu y K) (Ioc 0 ρ) := by
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := Geometry.Riemannian.NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  intro y hy
  have hp := (hgeo.2.2 y hy).2
  have heik := fun q hq => (hp.2.2 q hq).1
  simp only [gradient_eq_gradFun] at heik
  apply (h.monotoneOn_correctedIntrinsicDirichletEnergy y hp.1 hp.2.1 heik
    (fun q hq => (hp.2.2 q hq).2)).mono
  intro r hr
  exact ⟨hr.1, by linarith [hr.2, hgeo.1]⟩

/-- One original-source energy bound supplies an explicit budget for every
center and every smaller positive radius in the uniform geometric window. -/
theorem IsIntrinsicDomainStationary.correctedIntrinsicDirichletEnergy_le_uniform_budget
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ Geometry.Riemannian.framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    {Λ : ℝ} (henergy : (∫ x in riemannianBallOf g p 2,
      weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g) ≤ Λ) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ y ∈ riemannianBallOf g p (3 / 2), ∀ r : ℝ, 0 < r → r ≤ ρ →
      correctedIntrinsicDirichletEnergy hu y K r ≤
        Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
          ρ ^ (2 - (Module.finrank ℝ E : ℝ)) * Λ := by
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := Geometry.Riemannian.NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  intro y hy r hr hrρ
  have hmono := h.monotoneOn_correctedIntrinsicDirichletEnergy_on_uniform_ball
    p hK hι hinj hsec y hy
  apply (hmono ⟨hr, hrρ⟩ ⟨hgeo.1, le_rfl⟩ hrρ).trans
  have hsub : riemannianBallOf g y ρ ⊆ riemannianBallOf g p 2 :=
    (riemannianBallOf_mono g y (show ρ ≤ 4 * ρ by linarith [hgeo.1])).trans
      (hgeo.2.2 y hy).1
  have hi := setIntegral_mono_set (integrable_weakIntrinsicEnergyDensity hu).integrableOn
    (Eventually.of_forall fun x => weakIntrinsicEnergyDensity_nonneg hu x)
    (Eventually.of_forall fun x hx => hsub hx)
  have hb := (regularizedIntrinsicDirichletEnergy_le_scaled_energy hu y hgeo.1.le).trans
    (mul_le_mul_of_nonneg_left (hi.trans henergy)
      (Real.rpow_nonneg hgeo.1.le (2 - (Module.finrank ℝ E : ℝ))))
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by ring)

/-- The exact adjacent-drop estimate holds up to the uniform radius. Its
geometry is derived from sectional curvature and the injectivity lower bound. -/
theorem IsIntrinsicDomainStationary.correctedIntrinsicDirichletEnergy_inner_drop_on_uniform_ball
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ Geometry.Riemannian.framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hm : 0 < Module.finrank ℝ E) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ y ∈ riemannianBallOf g p (3 / 2), ∀ s r R B : ℝ,
      0 < s → s ≤ r → r < R → R ≤ ρ → correctedIntrinsicDirichletEnergy hu y K R ≤ B →
      let m := (Module.finrank ℝ E : ℝ)
      correctedIntrinsicDirichletEnergy hu y K r - correctedIntrinsicDirichletEnergy hu y K s ≤
        (s ^ (-m) - r ^ (-m)) / (r ^ (-m) - R ^ (-m)) *
          (correctedIntrinsicDirichletEnergy hu y K R -
            correctedIntrinsicDirichletEnergy hu y K r) +
          ((m + 2) * K ^ 2) * B * (r ^ 2 - s ^ 2) := by
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := Geometry.Riemannian.NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  intro y hy s r R B hs hsr hrR hRρ hB
  have hp := (hgeo.2.2 y hy).2
  have heik := fun q hq => (hp.2.2 q hq).1
  simp only [gradient_eq_gradFun] at heik
  exact h.correctedIntrinsicDirichletEnergy_inner_drop_le_outer_drop y hp.1 hp.2.1 heik
    (fun q hq => (hp.2.2 q hq).2) hm hs hsr hrR (by linarith [hgeo.1]) hB

/-- The same explicit normal window controls radial energy by a dyadic drop. -/
theorem IsIntrinsicDomainStationary.scaled_intrinsicRadialEnergy_le_dyadic_drop_on_uniform_ball
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ Geometry.Riemannian.framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hm : 0 < Module.finrank ℝ E) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ y ∈ riemannianBallOf g p (3 / 2), ∀ r : ℝ, 0 < r → 2 * r ≤ ρ →
      let m := (Module.finrank ℝ E : ℝ)
      r ^ (-m) * intrinsicRadialEnergy hu y r ≤
        (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
          (correctedIntrinsicDirichletEnergy hu y K (2 * r) -
            correctedIntrinsicDirichletEnergy hu y K r) := by
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := Geometry.Riemannian.NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  intro y hy r hr hrρ
  have hp := (hgeo.2.2 y hy).2
  have heik := fun q hq => (hp.2.2 q hq).1
  simp only [gradient_eq_gradFun] at heik
  exact h.scaled_intrinsicRadialEnergy_le_dyadic_drop y hp.1 hp.2.1 heik
    (fun q hq => (hp.2.2 q hq).2) hm hr (by linarith [hgeo.1])


end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
