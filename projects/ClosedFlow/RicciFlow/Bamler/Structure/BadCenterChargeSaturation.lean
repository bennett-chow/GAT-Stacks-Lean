/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowRealCutoffFibers

/-! # Own-pole saturation and the projected bad image

Three pieces of the bad-center charging step of Bamler III, Proposition 17.3
(arXiv:2009.03243v2, own-pole saturation and display `eq_phi_S_small`).

* At an equality stop, lower bounds for the transformed prefix means and the
  last diagonal entry of the lower triangular transformation give
  `D₀(ρ) ≥ σ(1-η)/(4 det A_ρ)`.
* Bounds for the projected images of the bad centers with stops above `1/k`
  pass to the image of all bad centers, with one measurable hull.
* The closed-row real-cutoff selector then needs only the vanishing outer
  measure of the projected actual bad set at every integer cutoff.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Own-pole saturation at an equality stop. The two transformed prefix
means are at least one quarter at scale `ρ`, written in original units: the
first prefix is scaled by `A₀₀` and the two-Jacobian by `det A`. -/
theorem stopping_cost_ge_of_transformed_prefix_lower
    {σ η ρ D M₁ M₂ : ℝ} (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hη : η ∈ Ico (0 : ℝ) 1)
    (hlow : A 0 1 = 0) (h00 : 0 < A 0 0) (h11 : 1 - η ≤ A 1 1)
    (heq : D = σ / ρ ^ 2 * min M₁ M₂)
    (hM₁ : ρ ^ 2 / 4 ≤ A 0 0 * M₁) (hM₂ : ρ ^ 2 / 4 ≤ A.det * M₂) :
    0 < A.det ∧ σ * (1 - η) / (4 * A.det) ≤ D := by
  have hη1 : 0 < 1 - η := by linarith only [hη.2]
  have h11p : 0 < A 1 1 := hη1.trans_le h11
  have hdet : A.det = A 0 0 * A 1 1 := by
    rw [Matrix.det_fin_two, hlow, zero_mul, sub_zero]
  have hdp : 0 < A.det := by rw [hdet]; exact mul_pos h00 h11p
  refine ⟨hdp, ?_⟩
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  set L := ρ ^ 2 * (1 - η) / (4 * A.det) with hL
  have hL1 : L ≤ M₁ := by
    rw [hL, div_le_iff₀ (by positivity), hdet]
    have h := mul_le_mul_of_nonneg_left hM₁ h11p.le
    nlinarith only [h, h11, hρ2, h00, mul_nonneg hρ2.le h00.le,
      mul_le_mul_of_nonneg_left h11 (mul_nonneg hρ2.le h00.le)]
  have hL2 : L ≤ M₂ := by
    rw [hL, div_le_iff₀ (by positivity)]
    nlinarith only [hM₂, hη.1, hρ2, hdp]
  have hmin : L ≤ min M₁ M₂ := le_min hL1 hL2
  rw [heq]
  calc σ * (1 - η) / (4 * A.det) = σ / ρ ^ 2 * L := by
        rw [hL]; field_simp
    _ ≤ σ / ρ ^ 2 * min M₁ M₂ :=
        mul_le_mul_of_nonneg_left hmin (div_nonneg hσ.le hρ2.le)

/-- Increasing families of bad centers: a uniform bound for the projected
images at every lower stopping cutoff passes to the full projected image,
and one measurable hull carries the same bound. -/
theorem exists_measurable_hull_of_monotone_image_bounds
    {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (Φ : X → Y)
    (S : ℕ → Set X) (hS : Monotone S) (ε : ℝ≥0∞)
    (hbound : ∀ k, ν (Φ '' S k) ≤ ε) :
    ∃ B : Set Y, MeasurableSet B ∧ Φ '' (⋃ k, S k) ⊆ B ∧ ν B ≤ ε := by
  have hmono : Monotone fun k => Φ '' S k := fun _ _ hkl => image_mono (hS hkl)
  have himage : ν (Φ '' ⋃ k, S k) ≤ ε := by
    rw [image_iUnion, hmono.measure_iUnion]
    exact iSup_le hbound
  exact ⟨toMeasurable ν (Φ '' ⋃ k, S k), measurableSet_toMeasurable _ _,
    subset_toMeasurable _ _, by rw [measure_toMeasurable]; exact himage⟩

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The actual projected failures on row `i` at integer cutoff `m`: the
parameters `(t, y(t,x))` of spacetime points `(x, t)` in the open box below the cutoff where
the test fails. -/
def closedRowProjectedBadSet (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (P : ℕ → ℝ → X.data.M → Prop) (m : ℕ) :
    Set (ℝ × (ℝ × ℝ)) :=
  (fun z : X.data.M × ℝ => (z.2, y 0 z.2 z.1, y 1 z.2 z.1)) ''
    {z | z.2 ∈ Ioo (-2 : ℝ) (-1) ∧ y 0 z.2 z.1 ∈ Ioo (-1 : ℝ) 1 ∧
      y 1 z.2 z.1 ∈ Ioo (-1 : ℝ) 1 ∧
      kernelPotential X.data.S.base.metric X.kernel z.2 0 X.data.basepoint z.1 ≤ (m : ℝ) ∧
      ¬ P m z.2 z.1}

/-- The real-cutoff regular-fiber selector on the closed rows, with the
measurable hulls and the failure inclusion discharged internally. The only
remaining bad-set input is that the outer measure of the actual projected
failure set vanishes along the rows at each integer cutoff. -/
theorem exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδ : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      0 (δ i) 1 (X i).data.basepoint (y i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
      0 (δ i) 1 (X i).data.basepoint)
    (hst : ∀ i, (X i).almostStatic (δ i))
    (Ψ : ∀ i, ℝ → EuclideanSpace ℝ (Fin 2) → (X i).data.M) (F₀ : ℝ)
    (hΨdiff : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      DifferentiableAt ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ i t z))) z)
    (hΨderiv : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      ‖fderiv ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ i t z))) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 4)
    (hΨcenter : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) →
      ‖WithLp.toLp 2 (fun j => y i j t (Ψ i t 0))‖ ≤ 1 / 4)
    (hΨpotential : ∀ i t, t ∈ Icc (-2 : ℝ) (-1) → ∀ z ∈ Metric.closedBall 0 3,
      kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint
        (Ψ i t z) ≤ F₀)
    (P : ∀ i, ℕ → ℝ → (X i).data.M → Prop)
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume))
      (closedRowProjectedBadSet (X i) (y i) (P i) m)) atTop (𝓝 0)) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X i).data.S.base.metric t)
          (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
            (X i).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
          (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
              (X i).data.basepoint x ≤ F → P i (max 1 (Nat.ceil F)) (z i).time x := by
  let ν : Measure (ℝ × (ℝ × ℝ)) := volume.prod (volume.prod volume)
  let B := fun i m => toMeasurable ν (closedRowProjectedBadSet (X i) (y i) (P i) m)
  refine exists_common_actual_closed_row_regular_fibers_on_real_cutoffs hdim X δ y htime hδ
    ha hJ hy hss hst Ψ F₀ hΨdiff hΨderiv hΨcenter hΨpotential P B
    (fun i m => measurableSet_toMeasurable _ _)
    (fun m => by simpa only [B, ν, measure_toMeasurable] using hsmall m) ?_
  intro i m t ht x hx₀ hx₁ hcut hfail
  exact subset_toMeasurable _ _ ⟨(x, t), ⟨ht, hx₀, hx₁, hcut, hfail⟩, rfl⟩

end RicciFlow.Bamler.Structure
