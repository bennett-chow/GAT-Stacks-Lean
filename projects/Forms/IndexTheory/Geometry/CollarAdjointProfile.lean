import IndexTheory.Geometry.CollarColumnAPS
import IndexTheory.Geometry.CollarModeHeatAdj
import IndexTheory.Geometry.OddSignatureOperatorSymmetry3
import IndexTheory.Hodge.CollarGluingPlus

/-! # The adjoint APS profile and its actual spectral boundary conditions
The orientation/eigenvalue and support lemmas are recovered from QSP’s existing
`work/della/claude1015/OM/CollarCylinderH4Minus.lean`.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

namespace Collar

section OppositeEigen

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] (h : SmoothRiemannianMetric (𝓡 3) Y)
  (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- **Orientation reversal for `B_odd`.** `B_odd, −o = −B_odd, o` on `Ω¹ × Ω³`. -/
theorem oddSignatureOperator3_opposite (β : DifferentialForm (𝓡 3) Y 1)
    (γ : DifferentialForm (𝓡 3) Y 3) :
    oddSignatureOperator3 h oY.opposite (β, γ) = -oddSignatureOperator3 h oY (β, γ) := by
  rw [oddSignatureOperator3_apply, oddSignatureOperator3_apply, metricHodgeStar3Three_opposite,
    metricHodgeStar3One_opposite, metricHodgeStar3Two_opposite]
  have hd : ∀ {k : ℕ} (w : DifferentialForm (𝓡 3) Y k),
      DifferentialForm.exteriorDerivative (-w) = -DifferentialForm.exteriorDerivative w :=
    fun w => map_neg (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓡 3) (M := Y) _) w
  rw [hd, hd, Prod.neg_mk, neg_add]

/-- **Eigenforms of `B` under orientation reversal**: `Bξ = λξ` for `o_Y` iff `Bξ = −λξ` for
`−o_Y`. -/
theorem isBEigen_opposite {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
    DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {lam : ℝ}
    (hξ : IsBEigen h oY ξ lam) : IsBEigen h oY.opposite ξ (-lam) := by
  refine ⟨?_, ?_⟩
  · rw [evenSignatureOperator3_opposite, LinearMap.neg_apply, hξ.1, neg_smul]
  · rw [oddSignatureOperator3_opposite, hξ.2, neg_smul]

end OppositeEigen

end Collar

namespace SpectralEta

/-- Cut-off mode profiles vanish off the window `[-R/2, ε]` when `ψ = 0` on `(R/2, ∞)` and on
`(-∞, -ε)`. -/
theorem adjProfile_eq_zero_off {ψ : ℝ → ℝ} {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (lam v t : ℝ) {s : ℝ} (hs : s < -R / 2 ∨ ε < s) :
    adjProfile ψ lam v t s = 0 := by
  unfold adjProfile
  rcases hs with hs | hs
  · rw [hψ0 (-s) (by linarith), zero_mul]
  · rw [hψε (-s) (by linarith), zero_mul]

/-- The cut-off commutator profiles vanish off the same window. -/
theorem adjCommutator_eq_zero_off {ψ : ℝ → ℝ} {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (lam v t : ℝ) {s : ℝ} (hs : s < -R / 2 ∨ ε < s) :
    adjCommutator ψ lam v t s = 0 := by
  set O : Set ℝ := Ioi (R / 2) ∪ Iio (-ε)
  have hO : IsOpen O := isOpen_Ioi.union isOpen_Iio
  have h0 : ∀ u ∈ O, ψ u = 0 := fun u hu => hu.elim (hψ0 u) (hψε u)
  have h1 : ∀ u ∈ O, deriv ψ u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h0 hu
  have h2 : ∀ u ∈ O, deriv (deriv ψ) u = 0 := fun u hu => deriv_eq_zero_of_eqOn_zero hO h1 hu
  have hmem : -s ∈ O := by
    rcases hs with hs | hs
    · exact Or.inl (by simp only [mem_Ioi]; linarith)
    · exact Or.inr (by simp only [mem_Iio]; linarith)
  unfold adjCommutator
  rw [h1 _ hmem, h2 _ hmem]
  ring

end SpectralEta


end IndexTheory

namespace IndexTheory.SpectralEta

/-- The adjoint profile has Dirichlet data at negative modes and Robin data at nonnegative
 modes; its zero-mode condition is Neumann. The coordinate is `s = -u`. -/
theorem adjProfile_aps {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    (∀ lam, lam < 0 → adjProfile ψ lam v t 0 = 0) ∧
      ∀ lam, 0 ≤ lam → HasDerivAt (adjProfile ψ lam v t) (-lam * adjProfile ψ lam v t 0) 0 := by
  refine ⟨fun lam hl => ?_, fun lam hl => ?_⟩
  · rw [(adjProfile_boundary hψ hψ1 lam v t).1]
    exact (apsHeatKernelAdj_boundary lam ht v).2 hl
  · have hd : HasDerivAt (adjProfile ψ lam v t) (deriv (adjProfile ψ lam v t) 0) 0 :=
      ((contDiff_adjProfile hψ lam v t).differentiable (by simp)).differentiableAt.hasDerivAt
    obtain ⟨hF0, hF1⟩ := adjProfile_boundary hψ hψ1 lam v t
    have hk := (apsHeatKernelAdj_boundary lam ht v).1 hl
    convert hd using 1
    rw [hF1, hk.deriv, hF0]
    ring

/-- The adjoint commutator vanishes near the boundary cutoff plateau. -/
theorem adjCommutator_eventuallyEq_zero {ψ : ℝ → ℝ}
    (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) (lam v t : ℝ) :
    adjCommutator ψ lam v t =ᶠ[𝓝 0] fun _ => 0 := by
  have e1 : ψ =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := hψ1
  have d1 : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [e1.deriv] with u hu
    rw [hu, deriv_const]
  have d2 : deriv (deriv ψ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [d1.deriv] with u hu
    rw [hu, deriv_const]
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto (0 : ℝ)
  filter_upwards [hneg.eventually d1, hneg.eventually d2] with s h1 h2
  unfold adjCommutator
  rw [h1, h2]
  ring

/-- The adjoint commutator satisfies both adjoint APS boundary conditions. -/
theorem adjCommutator_aps {ψ : ℝ → ℝ}
    (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1) (t v : ℝ) :
    (∀ lam, lam < 0 → adjCommutator ψ lam v t 0 = 0) ∧
      ∀ lam, 0 ≤ lam → HasDerivAt (adjCommutator ψ lam v t)
        (-lam * adjCommutator ψ lam v t 0) 0 := by
  refine ⟨fun lam _ => (adjCommutator_eventuallyEq_zero hψ1 lam v t).eq_of_nhds, fun lam _ => ?_⟩
  have he := adjCommutator_eventuallyEq_zero hψ1 lam v t
  rw [he.eq_of_nhds, mul_zero]
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he

end IndexTheory.SpectralEta
