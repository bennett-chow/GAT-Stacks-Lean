import Continuation.SignatureWeitzenbock.All

/-! Consumers of the original codifferential and differential Weitzenbock identity. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.DifferentialForm IndexTheory
open scoped Manifold ContDiff BigOperators
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) (u v : TangentSpace I x) :
    metricHodgeLaplacianTwoForm g o α x ![u, v] =
      -roughLap0SField g (AlternatingSection.toMultilinearSection α) x ![u, v] +
        smoothTwoFormCurvaturePotential g α x ![u, v] :=
  congrArg (fun A : Tensor0SField ∞ 2 (I := I) (M := M) => A x ![u, v])
    (metricHodgeLaplacianTwoForm_weitzenbock g o α)

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) (x : M) (v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (totalNabla0SFun 2 (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricCodifferentialThreeForm g o α)) x)
        ![v] = 0 := by
  have h := metricCodifferentialTwoForm_eq_neg_trace g o
    (metricCodifferentialThreeForm g o α) x v
  rw [metricCodifferentialTwoForm_threeForm] at h
  change (0 : ℝ) = -_ at h
  exact neg_eq_zero.mp h.symm

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o α = 0 ↔
      roughLap0SField g (AlternatingSection.toMultilinearSection α) =
        AlternatingSection.toMultilinearSection (smoothTwoFormCurvaturePotential g α) := by
  let R : Tensor0SField ∞ 2 (I := I) (M := M) :=
    roughLap0SField g (AlternatingSection.toMultilinearSection α)
  let K : Tensor0SField ∞ 2 (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection (smoothTwoFormCurvaturePotential g α)
  change metricHodgeLaplacianTwoForm g o α = 0 ↔ R = K
  have he : (AlternatingSection.toMultilinearSection (metricHodgeLaplacianTwoForm g o α) :
      Tensor0SField ∞ 2 (I := I) (M := M)) = -R + K :=
    metricHodgeLaplacianTwoForm_weitzenbock g o α
  constructor
  · intro h
    rw [h] at he
    have hz : -R + K = 0 := he.symm
    exact neg_add_eq_zero.mp hz
  · intro h
    rw [h] at he
    have hz : (AlternatingSection.toMultilinearSection (metricHodgeLaplacianTwoForm g o α) :
        Tensor0SField ∞ 2 (I := I) (M := M)) = 0 := he.trans (neg_add_cancel _)
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    exact congrArg (fun A : Tensor0SField ∞ 2 (I := I) (M := M) => A x) hz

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
    ∃ α : DifferentialForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 2,
      metricCodifferentialTwoForm g o α 0 ≠ 0 ∧
      metricTraceFirstTwo0STensor g (totalNabla0SFun 2 (LeviCivita g)
        (AlternatingSection.toMultilinearSection α) 0) ≠ 0 := by
  obtain ⟨b0, hb, _⟩ := exists_pos_metricOrthonormalBasis g o 0 (by norm_num)
  let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := b0
  change ∀ i j, g.inner 0 (b i) (b j) = if i = j then 1 else 0 at hb
  let three : (Fin 4 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0, 1, 2]
  let η : DifferentialForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) 2 :=
    modelForm (fun y => three.curryLeft y) three.curryLeft.contDiff
  have ht : three ![b 0, b 1, b 2] = 1 := by
    rw [ContinuousAlternatingMap.elementaryCovector_apply, Matrix.det_fin_three]
    simp
  have hd : exteriorDerivative η 0 = (3 : ℝ) • three := by
    rw [exteriorDerivative_eq_mextDeriv, TauCeti.mextDeriv_eq_extDeriv]
    change extDeriv (fun y => three.curryLeft y) 0 = (3 : ℝ) • three
    rw [extDeriv, three.curryLeft.fderiv,
      ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
    exact (Nat.cast_smul_eq_nsmul ℝ 3 three).symm
  let α := metricHodgeStarTwoForm g o η
  have hn : metricCodifferentialTwoForm g o α 0 ≠ 0 := by
    intro hz
    have hs : metricHodgeStarThreeForm g o (exteriorDerivative η) 0 = 0 := by
      change (-metricHodgeStarThreeForm g o
        (exteriorDerivative (metricHodgeStarTwoForm g o α))) 0 = 0 at hz
      have hi : metricHodgeStarTwoForm g o α = η := metricHodgeStarTwoForm_apply_twice g o η
      rw [hi] at hz
      change -(metricHodgeStarThreeForm g o (exteriorDerivative η) 0) = 0 at hz
      exact neg_eq_zero.mp hz
    have he : metricHodgeStarOneForm g o
        (metricHodgeStarThreeForm g o (exteriorDerivative η)) 0 = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      rw [metricHodgeStarOneForm_apply_orthonormal g o _ 0 b hb]
      simp only [hs]
      change (∑ i, metricVolumeFormAt g o 0 (Fin.cons (b i) v) * 0) = 0
      simp only [mul_zero, Finset.sum_const_zero]
    rw [metricHodgeStarOneForm_threeForm] at he
    have hc := congrArg (fun A => A ![b 0, b 1, b 2]) he
    change -(exteriorDerivative η 0 ![b 0, b 1, b 2]) = 0 at hc
    rw [hd] at hc
    change -((3 : ℝ) * three ![b 0, b 1, b 2]) = 0 at hc
    rw [ht] at hc
    norm_num at hc
  refine ⟨α, hn, ?_⟩
  intro hz
  apply hn
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  change metricCodifferentialTwoForm g o α 0 v = 0
  rw [hv, metricCodifferentialTwoForm_eq_neg_trace]
  have ht0 := congrArg (fun T => T ![v 0]) hz
  rw [metricTraceFirstTwo0STensor_apply] at ht0
  change metricTraceFirstTwo0SAt g (totalNabla0SFun 2 (LeviCivita g)
    (AlternatingSection.toMultilinearSection α) 0) ![v 0] = 0 at ht0
  exact neg_eq_zero.mpr ht0
