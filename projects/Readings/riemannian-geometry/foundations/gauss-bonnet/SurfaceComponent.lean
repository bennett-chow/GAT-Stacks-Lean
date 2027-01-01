import SurfaceForms

/-! Identify the curvature integrand on an oriented orthonormal pair. -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators Real
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
namespace IndexTheory.EvenRank

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
variable (g : SmoothRiemannianMetric (𝓡 2) M) (o : ManifoldOrientation (𝓡 2) M 2)
set_option maxHeartbeats 1400000

/-- The two nonzero terms of the metric contraction are equal. -/
theorem surface_trace (x : M) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) (v : Fin 2 → TangentSpace (𝓡 2) x) :
    pairedVolume g o 0 1 x v = 2 * metricRm04At g x (vec4 (v 0) (v 1) (b 1) (b 0)) := by
  let A := metricVolumeFormAt g o x
  have hp : A b = 1 := metricVolumeFormAt_apply_basis g o x b hb ho
  have hn : A (b ∘ Equiv.swap 0 1) = -1 := by
    rw [← hp]
    exact A.toAlternatingMap.map_swap b (show (0 : Fin 2) ≠ 1 by decide)
  have hz (i : Fin 2) : A (fun _ => b i) = 0 :=
    A.toAlternatingMap.map_eq_zero_of_eq _ rfl (show (0 : Fin 2) ≠ 1 by decide)
  have h := DifferentialGeometry.Geometry.Connection.rm04OutputSkewAt_of_leviCivita_realizes
    g (metricRm04 g) (metricCurvatureSections g).rm04Realizes (v 0) (v 1) (b 0) (b 1)
  simp only [metricRm04_apply] at h
  let w (i j : Fin 2) (a : Fin 2) := if a.val = 0 then b i else
    if a.val = 0+1 then b j else v a
  have e : pairedVolume g o 0 1 x v =
      ∑ j, ∑ i, A (w i j) * metricRm04At g x (vec4 (v 0) (v 1) (b j) (b i)) := by
    rw [pairedVolume, dite_eq_left (by decide)]
    rw [insertCurvature_apply g _ _ _ x b hb, pairedVolume]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    change metricVolumeForm g o x (w i j) *
      metricRm04At g x (vec4 (v 0) (v 1) (b j) (b i)) = _
    rw [metricVolumeForm_apply]
  have w0 (i : Fin 2) : w i i = fun _ => b i := by funext a; fin_cases a <;> rfl
  have w1 : w 0 1 = b := by funext a; fin_cases a <;> rfl
  have w2 : w 1 0 = b ∘ Equiv.swap 0 1 := by funext a; fin_cases a <;> rfl
  rw [e]
  simp only [Fin.sum_univ_two, w1, w2, w0, hp, hn, hz, h]
  ring

/-- The curvature two-form evaluated on a positive orthonormal pair is the
sectional curvature, with the input and output slots in opposite order. -/
theorem surface_component (x : M) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) :
    surfaceCurvature g o x b = metricRm04At g x (vec4 (b 0) (b 1) (b 1) (b 0)) := by
  have h := DifferentialGeometry.Geometry.Connection.rm04InputSkewAt_of_leviCivita_realizes
    g (metricRm04 g) (metricCurvatureSections g).rm04Realizes (b 0) (b 1) (b 1) (b 0)
  simp only [metricRm04_apply] at h
  have neq : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro he
    have he' := DFunLike.congr_fun he 0
    simp at he'
  have all : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Fintype.card_perm, neq]
  change (1 / 2 : ℝ) * ((Fintype.card (Equiv.Perm (Fin 2)) : ℝ)⁻¹ *
      ContinuousMultilinearMap.alternatization (pairedVolume g o 0 1 x) b) = _
  erw [ContinuousMultilinearMap.alternatization_apply_apply]
  rw [all, Finset.sum_insert (by simpa only [Finset.mem_singleton] using neq),
    Finset.sum_singleton]
  simp [Fintype.card_perm]
  erw [surface_trace g o x b hb ho b, surface_trace g o x b hb ho (b ∘ Equiv.swap 0 1)]
  simp [h]
  ring

end IndexTheory.EvenRank
