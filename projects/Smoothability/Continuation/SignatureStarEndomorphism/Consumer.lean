import Continuation.SignatureStarEndomorphism.All

/-! Consumers of the actual star, its nonzero eigenspaces and its local analytic action. -/
open IndexTheory
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.HomConnectionGen
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace SignatureStarConsumer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private theorem star_coordinates
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hp : b.orientation = o.orientation x)
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormCoordinates (metricHodgeStarTwoFormEndomorphism g o x a) b =
      let v := twoFormCoordinates a b
      ![v 5, -v 4, v 3, v 2, -v 1, v 0] := by
  obtain ⟨α, hα⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x a
  rw [← hα, metricHodgeStarTwoFormEndomorphism_apply_section]
  exact metricHodgeStarTwoForm_twoFormCoordinates g o α x b hb hp

private theorem nonzero_star_eigenvector
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (c : ℝ) (hc : c ^ 2 = 1) :
    ∃ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      a ≠ 0 ∧ metricHodgeStarTwoFormEndomorphism g o x a = c • a := by
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let a := twoFormOfCoordinates b ![1, 0, 0, 0, 0, c]
  have hv : twoFormCoordinates a b = ![1, 0, 0, 0, 0, c] :=
    twoFormCoordinates_ofCoordinates b _
  refine ⟨a, ?_, ?_⟩
  · intro hz
    have h := congrArg (fun z => twoFormCoordinates z b 0) hz
    change twoFormCoordinates a b 0 = 0 at h
    rw [hv] at h
    norm_num at h
  · apply (twoFormCoordinatesEquiv b).injective
    change twoFormCoordinates (metricHodgeStarTwoFormEndomorphism g o x a) b =
      twoFormCoordinates (c • a) b
    have hmul : twoFormCoordinates (c • a) b = c • twoFormCoordinates a b := rfl
    rw [star_coordinates g o x b hb hp, hmul, hv]
    funext i
    fin_cases i <;> simp; nlinarith

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    (∃ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      a ≠ 0 ∧ metricHodgeStarTwoFormEndomorphism g o x a = a) ∧
    (∃ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      a ≠ 0 ∧ metricHodgeStarTwoFormEndomorphism g o x a = -a) := by
  constructor
  · simpa only [one_smul] using nonzero_star_eigenvector g o x 1 (by norm_num)
  · obtain ⟨a, ha, h⟩ := nonzero_star_eigenvector g o x (-1) (by norm_num)
    exact ⟨a, ha, h.trans (neg_one_smul ℝ a)⟩

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    Function.Bijective (metricHodgeStarTwoFormEndomorphism g o x) := by
  have h := metricHodgeStarTwoFormEndomorphism_comp_self g o x
  have hi : Function.Involutive (metricHodgeStarTwoFormEndomorphism g o x) := by
    intro a
    exact congrArg (fun L => L a) h
  exact hi.bijective

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hself : ∀ y, metricHodgeStarTwoFormEndomorphism g o y (a y) = a y) :
    metricHodgeStarTwoFormEndomorphism g o p
      (rawBundleConnLap g ((LeviCivita g).alternating 2) a p) =
      rawBundleConnLap g ((LeviCivita g).alternating 2) a p := by
  have h := metricHodgeStarTwoFormEndomorphism_rawBundleConnLap g o ha
  have hf : (fun y => metricHodgeStarTwoFormEndomorphism g o y (a y)) = a := funext hself
  rw [hf] at h
  exact h.symm

end SignatureStarConsumer
