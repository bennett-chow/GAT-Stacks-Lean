import Continuation.SignatureSmoothHodge.All

/-! Consumers of the original smooth Hodge operators and their geometric normalizations. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory
open scoped Manifold ContDiff BigOperators

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example [BoundarylessManifold I M] (α : DifferentialForm I M 0) :
    exteriorDerivative (exteriorDerivative α) = 0 := exteriorDerivative_sq α

variable [FiniteDimensional ℝ E]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

example (α : DifferentialForm I M 1) :
    metricHodgeStarThreeForm g o (metricHodgeStarOneForm g o α) = -α :=
  metricHodgeStarThreeForm_oneForm g o α

example (α : DifferentialForm I M 3) :
    metricHodgeStarOneForm g o (metricHodgeStarThreeForm g o α) = -α :=
  metricHodgeStarOneForm_threeForm g o α

example (α : DifferentialForm I M 2) :
    (metricHodgeStarTwoForm g o).symm (metricHodgeStarTwoForm g o α) = α :=
  (metricHodgeStarTwoForm g o).symm_apply_apply α

example [BoundarylessManifold I M] (α : DifferentialForm I M 3) :
    metricCodifferentialTwoForm g o (metricCodifferentialThreeForm g o α) = 0 :=
  metricCodifferentialTwoForm_threeForm g o α

example [BoundarylessManifold I M] (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o (metricHodgeStarTwoForm g o α) =
      metricHodgeStarTwoForm g o (metricHodgeLaplacianTwoForm g o α) :=
  metricHodgeLaplacianTwoForm_hodgeStar g o α

example [BoundarylessManifold I M] (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o.opposite α = metricHodgeLaplacianTwoForm g o α :=
  metricHodgeLaplacianTwoForm_opposite g o α
end General

/-- Private test construction of an actual original section. The coefficient-to-section
proof follows the fixed original ModelForms.ofContDiff construction. -/
private def modelForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (A : E → E [⋀^Fin k]→L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A) : DifferentialForm 𝓘(ℝ, E) E k :=
  ⟨fun x => A x, by
    intro x
    apply (contMDiffAt_section (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (E := Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace 𝓘(ℝ, E))
        ℝ (Bundle.Trivial E ℝ)) x).mpr
    convert hA.contMDiff x using 1
    funext y
    have h := continuousAlternatingMap_trivializationAt_apply
      (IM := 𝓘(ℝ, E)) (M := E) k x y
      (A y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℝ)
    exact h.trans (by
      rw [TangentBundle.symmL_model_space]
      ext v
      rfl)⟩

private local instance (x : Fin 4 → ℝ) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → ℝ))
private local instance (x : Fin 4 → ℝ) :
    NormedSpace ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → ℝ))

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ))
    (o : ManifoldOrientation 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 4) :
    ∃ (b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ))
      (α : DifferentialForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 2),
      (∀ i j, g.inner 0 (b i) (b j) = if i = j then 1 else 0) ∧
      b.orientation = o.orientation 0 ∧ α 0 ![b 0, b 1] = 1 ∧
      metricHodgeStarTwoForm g o α 0 ![b 2, b 3] = 1 := by
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o 0 (by norm_num)
  let area := ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0, 1]
  let α := modelForm (fun _ => area) contDiff_const
  have ha : α 0 ![b 0, b 1] = 1 := by
    change area ![b 0, b 1] = 1
    rw [ContinuousAlternatingMap.elementaryCovector_apply, Matrix.det_fin_two]
    simp
  refine ⟨b, α, hb, hp, ha, ?_⟩
  have h := congrFun (metricHodgeStarTwoForm_twoFormCoordinates g o α 0 b hb hp) (5 : Fin 6)
  change metricHodgeStarTwoForm g o α 0 ![b 2, b 3] = α 0 ![b 0, b 1] at h
  exact h.trans ha

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ))
    (o : ManifoldOrientation 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 4) :
    ∃ α : DifferentialForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 1,
      α 0 ![Pi.single 0 1] = 1 ∧
      metricHodgeStarThreeForm g o (metricHodgeStarOneForm g o α) 0 ![Pi.single 0 1] = -1 := by
  let b := Pi.basisFun ℝ (Fin 4)
  let form := ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0]
  let α := modelForm (fun _ => form) contDiff_const
  have ha : α 0 ![Pi.single 0 1] = 1 := by
    change form ![Pi.single 0 1] = 1
    have hb0 : b 0 = Pi.single 0 1 := Pi.basisFun_apply ℝ (Fin 4) 0
    rw [← hb0, ContinuousAlternatingMap.elementaryCovector_apply, Matrix.det_fin_one]
    simp
  refine ⟨α, ha, ?_⟩
  rw [metricHodgeStarThreeForm_oneForm]
  change -(α 0 ![Pi.single 0 1]) = -1
  rw [ha]
