import SmoothForms
import IndexTheory.Geometry.UnitSphereVolumeVanishing

noncomputable section

open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.EvenRank
variable {n m : ℕ}
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- The tautological derivatives lie in the orthogonal
complement of the actual unit section, so their metric volume vanishes. -/
theorem volume_vertical
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (p : MetricUnitTangent g) (X : Fin (n+1) → TangentSpace SModel p) :
    metricVolumeFormAt g o (base p) (fun i => tautologicalCovariantDerivative g p (X i)) = 0 := by
  let f : TangentSpace I (base p) →ₗ[ℝ] ℝ := (g.inner (base p) (vec p)).toLinearMap
  have hf : f ≠ 0 := by
    intro h
    have hh := congrArg (fun L : TangentSpace I (base p) →ₗ[ℝ] ℝ => L (vec p)) h
    change g.inner (base p) (vec p) (vec p) = 0 at hh
    have hunit : g.inner (base p) (vec p) (vec p) = 1 := p.2
    rw [hunit] at hh
    norm_num at hh
  apply ContinuousAlternatingMap.apply_eq_zero_of_common_kernel o.dimension_eq _ _ f hf
  exact fun i => tautologicalCovariantDerivative_orthogonal g p (X i)


/-- The top degree contraction with k curvature pairs. For k positive,
this is U_{k-1} in the book. The sum alternates the argument slots. -/
def mixed (k : ℕ) (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (p : MetricUnitTangent g) (X : Fin (n+1) → TangentSpace SModel p) : ℝ :=
  ((n+1).factorial / (2^k : ℝ)) * ((Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin (n+1)), Equiv.Perm.sign σ •
      pairedVolume g o 0 k (base p) (fun i =>
        if i.val < 2*k then mfderiv SModel I (projection g) p (X (σ i))
        else tautologicalCovariantDerivative g p (X (σ i))))

theorem mixed_zero (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (p : MetricUnitTangent g) (X : Fin (n+1) → TangentSpace SModel p) :
    mixed 0 g o p X = 0 := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [o.dimension_eq]; omega)
  have h (σ : Equiv.Perm (Fin (n+1))) :
      pairedVolume g o 0 0 (base p) (fun i => tautologicalCovariantDerivative g p (X (σ i))) = 0 := by
    change metricVolumeForm g o (base p) _ = 0
    rw [metricVolumeForm_apply]
    exact volume_vertical g o p (X ∘ σ)
  simp only [mixed, mul_zero, Nat.not_lt_zero, ↓reduceIte, h, smul_zero, Finset.sum_const_zero]

theorem mixed_last (hd : n+1 = 2*m)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (p : MetricUnitTangent g) (X : Fin (n+1) → TangentSpace SModel p) :
    coefficient m m * mixed m g o p X =
    DifferentialForm.pullback (projection g) (projection g).contMDiff (euler m g o) p X := by
  have h (i : Fin (n+1)) : i.val < 2*m := by omega
  change _ = (coefficient m m * (((n+1).factorial : ℝ) / 2^m)) *
    ((Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ)⁻¹ *
    ContinuousMultilinearMap.alternatization (pairedVolume g o 0 m (base p))
      (fun i => mfderiv SModel I (projection g) p (X i)))
  rw [mul_assoc]
  erw [ContinuousMultilinearMap.alternatization_apply_apply]
  simp only [mixed, h, ↓reduceIte]
  rfl
/-- Telescope the actual differential forms. Only the local recurrence for
each numerator is used. The endpoints are proved above, including the sign. -/
theorem transgression_of_recurrence (hd : n+1 = 2*m)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (step : ∀ k < m, ∀ (p : MetricUnitTangent g) (X : Fin (n+1) → TangentSpace SModel p),
      DifferentialForm.exteriorDerivative (numerator k g o) p X =
      mixed k g o p X -
        (2*((m-k-1 : ℕ) : ℝ)+1)/(2*((k : ℝ)+1)) * mixed (k+1) g o p X) :
    DifferentialForm.exteriorDerivative (angular m g o) =
      -DifferentialForm.pullback (projection g) (projection g).contMDiff (euler m g o) := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousAlternatingMap.ext
  intro X
  let L : DifferentialForm SModel (MetricUnitTangent g) n →ₗ[ℝ] ℝ :=
    { toFun := fun α => DifferentialForm.exteriorDerivative α p X
      map_add' := fun a b => by rw [DifferentialForm.exteriorDerivative_add]; rfl
      map_smul' := fun c a => by rw [DifferentialForm.exteriorDerivative_smul]; rfl }
  let f := fun k => coefficient m k * mixed k g o p X
  have hs (k : ℕ) (hk : k ∈ Finset.range m) :
      L (coefficient m k • numerator k g o) = f k - f (k+1) := by
    have hl := Finset.mem_range.mp hk
    rw [map_smul, smul_eq_mul]
    change coefficient m k * (DifferentialForm.exteriorDerivative (numerator k g o) p X) = _
    have hr : coefficient m k * ((2*((m-k-1 : ℕ) : ℝ)+1)/(2*((k : ℝ)+1))) =
        coefficient m (k+1) := by
      rw [← mul_div_assoc, coefficient_step hl, mul_div_cancel_right₀ _ (by positivity)]
    rw [step k hl, mul_sub, ← mul_assoc, hr]
  rw [DifferentialForm.neg_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul]
  change L (angular m g o) = _
  rw [angular, map_sum, Finset.sum_congr rfl hs, Finset.sum_range_sub']
  simp only [f, mixed_zero, mul_zero, zero_sub, mixed_last hd]

end IndexTheory.EvenRank
