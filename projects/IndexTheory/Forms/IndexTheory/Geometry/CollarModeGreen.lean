import IndexTheory.Geometry.CollarHalfStokes
import IndexTheory.Geometry.CollarHalfBoundary
import IndexTheory.Geometry.CollarModeForm

/-!
# Green's formula for a single collar mode

For a cut-off collar mode form and a test form in the positive signature complex, the slab
Green formula for the squared signature operator with the boundary term written in the mode
profile and the boundary slices of the test form.
-/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section ModeGreen

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

/-- The `L²(Y)` pairing of quadruples of forms of degrees `0, 1, 2, 3`. -/
def pair4 (ξ η : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
    DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3) : ℝ :=
  metricFormL2Inner h ξ.1 η.1 + metricFormL2Inner h ξ.2.1 η.2.1 +
    metricFormL2Inner h ξ.2.2.1 η.2.2.1 + metricFormL2Inner h ξ.2.2.2 η.2.2.2

/-- Slices `(a₀, a₁, a₂, -a₃)` of a tuple at time `t`. -/
def slices4 (t : ℝ) (φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3 :=
  (slice t φ.1, slice t φ.2.1, slice t φ.2.2.1, -slice t φ.2.2.2.1)

/-- Normal slices `(n₀, n₁, n₂, -n₃)` of a tuple at time `t`. -/
def normals4 (t : ℝ) (φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3 :=
  (slice t (normal φ.2.1), slice t (normal φ.2.2.1), slice t (normal φ.2.2.2.1),
    -slice t (normal φ.2.2.2.2))

private theorem mg_neg_neg {k : ℕ} (u v : DifferentialForm (𝓡 3) Y k) :
    metricFormL2Inner h (-u) (-v) = metricFormL2Inner h u v := by
  rw [← neg_one_smul ℝ u, ← neg_one_smul ℝ v, metricFormL2Inner_smul_left,
    metricFormL2Inner_smul_right]
  ring

theorem slicePairing_eq_pair4 (φ ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (t : ℝ) :
    slicePairing h φ ψ t = pair4 h (slices4 t φ) (normals4 t ψ) := by
  unfold slicePairing pair4 slices4 normals4
  rw [mg_neg_neg]

theorem pair4_smul_left (c : ℝ) (ξ η : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
    DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3) :
    pair4 h (c • ξ) η = c * pair4 h ξ η := by
  unfold pair4
  simp only [Prod.smul_fst, Prod.smul_snd, metricFormL2Inner_smul_left]
  ring

theorem pair4_comm (ξ η : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
    DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3) :
    pair4 h ξ η = pair4 h η ξ := by
  unfold pair4
  rw [metricFormL2Inner_symm h ξ.1, metricFormL2Inner_symm h ξ.2.1,
    metricFormL2Inner_symm h ξ.2.2.1, metricFormL2Inner_symm h ξ.2.2.2]

omit [T2Space Y] [CompactSpace Y] in
theorem slices4_eq_of_slicesMode {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {f : ℝ → ℝ}
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} (hφ : SlicesMode φ f ξ) (t : ℝ) :
    slices4 t φ = f t • ξ := by
  obtain ⟨h0, h1, h2, h3⟩ := hφ t
  unfold slices4
  rw [h0, h1, h2, h3]
  rfl

omit [T2Space Y] [CompactSpace Y] in
theorem normals4_eq_of_normalsMode {φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {f : ℝ → ℝ}
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} (hφ : NormalsMode φ f ξ) (t : ℝ) :
    normals4 t φ = f t • ξ := by
  obtain ⟨h0, h1, h2, h3⟩ := hφ t
  unfold normals4
  rw [h0, h1, h2, h3]
  rfl

omit [CompactSpace Y] in
/-- The mode form vanishes where its profile does. -/
theorem modeForm_vanishesOn (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) {O : Set (Y × ℝ)} (hO : ∀ p ∈ O, f p.2 = 0) :
    TupleVanishesOn (modeForm h oY f hf ξ) O := by
  intro p hp
  have hz : ∀ {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      timeScale f hf w p = 0 := fun w => by rw [timeScale_apply, hO p hp, zero_smul]
  have hz' : ∀ {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      (-timeScale f hf w) p = 0 := fun w => by rw [DifferentialForm.neg_apply, hz, smul_zero]
  have z0 : (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) p = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (timeScale f hf (lift ξ.1) + -metricHodgeStarFourForm (productMetric h)
      (timeFirstOrientation h oY) 0) p = 0
    rw [DifferentialForm.add_apply, hz, DifferentialForm.neg_apply,
      metricHodgeStarFourForm_apply_eq_zero _ _ z0, smul_zero, add_zero]
  · show (timeScale f hf (lift ξ.2.1) + metricHodgeStarThreeForm (productMetric h)
      (timeFirstOrientation h oY) (-timeScale f hf (lift ξ.2.2.2))) p = 0
    rw [DifferentialForm.add_apply, hz, metricHodgeStarThreeForm_apply_eq_zero _ _ (hz' _),
      add_zero]
  · show (timeScale f hf (lift ξ.2.2.1) + metricHodgeStarTwoForm (productMetric h)
      (timeFirstOrientation h oY) (timeScale f hf (lift ξ.2.2.1))) p = 0
    rw [DifferentialForm.add_apply, hz, metricHodgeStarTwoForm_apply_eq_zero _ _ (hz _), add_zero]
  · show (-timeScale f hf (lift ξ.2.2.2) + -metricHodgeStarOneForm (productMetric h)
      (timeFirstOrientation h oY) (timeScale f hf (lift ξ.2.1))) p = 0
    rw [DifferentialForm.add_apply, hz', DifferentialForm.neg_apply,
      metricHodgeStarOneForm_apply_eq_zero _ _ (hz _), smul_zero, add_zero]
  · show ((0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) + -metricHodgeStarZeroForm4
      (productMetric h) (timeFirstOrientation h oY) (timeScale f hf (lift ξ.1))) p = 0
    rw [DifferentialForm.add_apply, z0, DifferentialForm.neg_apply,
      metricHodgeStarZeroForm4_apply_eq_zero _ _ (hz _), smul_zero, add_zero]

/-- **Green's formula for a collar mode against an `Ω⁺` test tuple.** For a mode form
`φ = modeForm f ξ` (`Bξ = λξ`, `f = 0` on `(-∞, -R/2)`) and `G ∈ Ω⁺`,
`∫_{Y × (-R, 0]} (⟪D²φ, G⟫ - ⟪φ, D²G⟫) = 2 f(0) ⟨ξ, ν(DG)|₀⟩ - 2 (f'(0) - λ f(0)) ⟨x(G)|₀, ξ⟩`. -/
theorem setIntegral_mode_green
    {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3} {lam : ℝ} (hξ : IsBEigen h oY ξ lam)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 < R) (hf0 : ∀ s, s < -R / 2 → f s = 0)
    {G : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hG : G ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus) :
    ∫ p in (univ : Set Y) ×ˢ Ioc (-R) 0,
        (tupleInnerAt (productMetric h) p
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
              (modeForm h oY f hf ξ))) G -
        tupleInnerAt (productMetric h) p (modeForm h oY f hf ξ)
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
            ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G)))
        ∂riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (productMetric h) =
      2 * f 0 * pair4 h ξ (normals4 0
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac G)) -
        2 * (deriv f 0 - lam * f 0) * pair4 h (slices4 0 G) ξ := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h oY)
  have hφ := modeForm_mem_plus h oY f hf ξ
  have hO : IsOpen {p : Y × ℝ | p.2 < -R / 2} := isOpen_lt continuous_snd continuous_const
  have van := modeForm_vanishesOn h oY f hf ξ (O := {p : Y × ℝ | p.2 < -R / 2})
    fun p hp => hf0 p.2 hp
  have hmem : ∀ y : Y, ((y, -R) : Y × ℝ) ∈ {p : Y × ℝ | p.2 < -R / 2} := fun y => by
    show -R < -R / 2
    linarith
  have key := setIntegral_dirac_sq_green_slab h oY (modeForm h oY f hf ξ) G hR
    (fun y => van _ (hmem y)) (fun y => (van.dirac _ _ hO) _ (hmem y))
  have hd1 : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hN := normalsMode_dirac_plus h oY hφ hξ hd1 (slicesMode_modeForm h oY f hf ξ)
  rw [key, integralTopForm_slice_boundary_plus h oY hφ hG 0, slicePairing_eq_pair4,
    slicePairing_eq_pair4, slices4_eq_of_slicesMode (slicesMode_modeForm h oY f hf ξ),
    normals4_eq_of_normalsMode hN, pair4_smul_left, pair4_comm h (slices4 0 G),
    pair4_smul_left, pair4_comm h ξ (slices4 0 G)]
  beta_reduce
  ring

end ModeGreen

end Collar

end IndexTheory
