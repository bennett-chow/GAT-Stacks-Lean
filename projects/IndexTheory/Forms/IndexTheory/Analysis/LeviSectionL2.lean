import IndexTheory.Analysis.LeviL2

/-! # The canonical bounded-section map to transported L² -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace
namespace IndexTheory.LeviL2
open FibreTransport
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P)

/-- Fibre transport on bounded continuous sections, as a continuous linear map. -/
def bcfBCLM : (X →ᵇ V) →L[ℝ] (X →ᵇ Fib V) := by
  let L : (X →ᵇ V) →ₗ[ℝ] (X →ᵇ Fib V) :=
    { toFun := bcfB hP
      map_add' := fun u v => BoundedContinuousFunction.ext fun x => (B hP x).map_add (u x) (v x)
      map_smul' := fun r u => BoundedContinuousFunction.ext fun x => (B hP x).map_smul r (u x) }
  apply L.mkContinuousOfExistsBound
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_B hP).continuousOn
  refine ⟨max C 0, fun u => ?_⟩
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (le_max_right _ _) (norm_nonneg u))).mpr
  intro x
  change ‖B hP x (u x)‖ ≤ max C 0 * ‖u‖
  exact ((B hP x).le_opNorm _).trans (mul_le_mul
    ((hC x (mem_univ x)).trans (le_max_left _ _)) (u.norm_coe_le_norm x)
      (norm_nonneg _) (le_max_right _ _))

@[simp] theorem bcfBCLM_apply (u : X →ᵇ V) : bcfBCLM hP u = bcfB hP u := rfl

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The canonical map from bounded sections to L² after the metric fibre transport. -/
def toLpB : (X →ᵇ V) →L[ℝ] Lp (Fib V) 2 μ :=
  (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ).comp (bcfBCLM hP)

@[simp] theorem toLpB_apply (u : X →ᵇ V) :
    toLpB hP μ u = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) := rfl

/-- L² pairing is precisely the integral of the original fibre metric. -/
theorem inner_toLpB (u v : X →ᵇ V) :
    ⟪toLpB hP μ u, toLpB hP μ v⟫_ℝ = ∫ x, P x (u x) (v x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP u),
    BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP v)] with x hu hv
  rw [toLpB_apply, toLpB_apply, hu, hv, bcfB_apply, bcfB_apply]
  exact inner_B hP x _ _

end IndexTheory.LeviL2
