/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRotationEveryGerm
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundAny
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior

/-! # Upper bound for the physical top-line energy before the joining scale -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The fixed-gap physical top energy X is uniformly bounded on the exterior
scalar band. The bound is independent of the joining scale, coefficient germ and point. -/
theorem original_signed_axial_energy_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) {γ : ℝ} (hγ : 0 < γ) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Fin 3 → TangentSpace 𝓘(ℝ, E) x) (G : PotentialSynchronousFrameAt g f x b)
        (μ : Fin 3 → ℝ) (k : Fin 3),
      horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ →
      (∀ j, j ≠ k → γ ≤ μ k - μ j) →
      horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain →
      ∀ u : Fin 3 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        (∀ j, u j x = if j = k then 1 else 0) →
        (∀ᶠ y in 𝓝 x,
          g.inner y (topCoefficientsField G.horizontal u y)
            (topCoefficientsField G.horizontal u y) = 1 ∧
          g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
          horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
            Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
              topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
                (fun j => u j y)) →
        let n := topCoefficientsField G.horizontal u
        let e := signedDifferentiationFrame g hdim x
        Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
          (metricCov g (fun y => n y) x (e i x))) ≤ C := by
  obtain ⟨F₁,J,hF₁,hJ,hcoeff⟩ := original_synchronous_hodge_first_derivative_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₂,B,_,hB,hrot⟩ := original_signed_rotation_for_every_principal_germ_of_zero_avr hn
    hdim hzero κ hcompare hreg hexclude hγ
  let D := 8*J^2/γ+B
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨max F₁ F₂,Real.sqrt (D/γ),hF₁.trans (le_max_left _ _),Real.sqrt_pos.mpr
    (div_pos hD hγ),?_⟩
  intro x hf hs b G μ k hd hgap hdom u hu hue n e
  have hF := (le_max_left _ _).trans hf
  have he₀ : 0 ≤ signedBandError (f x) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he₁ : signedBandError (f x) ≤ 1 := by
    have hfx := hF₁.trans hF
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith only [hfx] : 0 < 1+f x))).mpr
    exact Real.one_le_sqrt.mpr (by linarith only [hfx])
  let H := horizontalHodgeSectionalMatrix g G.horizontal
  have hrow (i : Fin 4) :
      ∑ j ∈ Finset.univ.erase k, (mvfderiv 𝓘(ℝ, E) (fun y => H y j k) x (e i x))^2 /
          (μ k-μ j) ≤ 2*(J^2/γ) := by
    calc _ ≤ ∑ _j ∈ Finset.univ.erase k, J^2/γ := by
           apply Finset.sum_le_sum
           intro j hj
           have hden := hgap j (Finset.ne_of_mem_erase hj)
           have hunit : g.inner x (e i x) (e i x) = 1 := by
             simpa only [e,ite_true] using signedDifferentiationFrame_orthonormal g hdim x i i
           have hj' := hcoeff x hF hs b G (e i x) hunit j k
           have hsq := (sq_le_sq₀ (abs_nonneg _) hJ.le).mpr hj'
           rw [sq_abs] at hsq
           exact div_le_div₀ (sq_nonneg J) hsq hγ hden
         _ = _ := by simp
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ => hrow i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have h := hrot x ((le_max_right _ _).trans hf) hs b G μ k hd hgap hdom u hu hue
  have herr := (sq_le_sq₀ he₀ zero_le_one).2 he₁
  rw [one_pow] at herr
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ hγ).mpr
  dsimp only [D]
  change γ*(∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
    (metricCov g (fun y => n y) x (e i x))) ≤
    (∑ i, ∑ j ∈ Finset.univ.erase k, (mvfderiv 𝓘(ℝ, E)
      (fun y => H y j k) x (e i x))^2/(μ k-μ j))+B*(signedBandError (f x))^2 at h
  change _ ≤ 4*(2*(J^2/γ)) at hsum
  rw [show 8*J^2/γ = 4*(2*(J^2/γ)) by ring, mul_comm _ γ]
  exact h.trans ((add_le_add hsum (mul_le_mul_of_nonneg_left herr hB.le)).trans (by rw [mul_one]))

end RicciFlow.VolumeDichotomy
