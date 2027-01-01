import IndexTheory.Geometry.SignatureInteriorTests
import IndexTheory.Analysis.LeviSectionL2

/-! # Faithfulness of L² on physical closed signature graphs -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction InnerProductSpace
namespace IndexTheory
open Collar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
local notation "Sections" => K →ᵇ Whitney.FormFibre4 W.n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "μK" => Measure.comap (Subtype.val : K → M) μM
private local instance : IsFiniteMeasure μK := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' μM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance
private local instance graphLpFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance graphLpFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "hP" => posPairing_augPair W g (continuous_subtype_val : Continuous (Subtype.val : K → M))
local notation "J" => LeviL2.toLpB hP μK
local notation "H" => Lp (FibreTransport.Fib (Whitney.FormFibre4 W.n)) 2 μK

/-- On a regular closed compact domain, the canonical L² map loses no section belonging to
an actual closed smooth signature graph. Auxiliary Whitney components are not discarded. -/
theorem eq_zero_of_toLpB_eq_zero_of_mem_squaredGraphClosure
    (A : Submodule ℝ FormsM) {u v : Sections}
    (huv : (u,v) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure)
    (hK : K ⊆ closure (_root_.interior K)) (hz : J u = 0) : u = 0 := by
  apply eq_zero_of_physical_smooth_interior_tests W K g A u hK
    (fun x => exists_form_value_of_mem_squaredGraphClosure W K g o A huv x)
  intro Φ _ χ hχ _ _
  let Ψ := signatureTupleCutoff χ hχ Φ
  have hh := LeviL2.inner_toLpB hP μK u (W.formRestriction4 K Ψ)
  rw [hz,inner_zero_left] at hh
  have hzero : (∫ x : K, augPair W g x (u x) (formVec4 W Ψ x) ∂μK) = 0 := hh.symm
  have hcompact : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let f : M → ℝ := fun x => augPair W g x
    (if hx : x ∈ K then u ⟨x,hx⟩ else 0) (formVec4 W Ψ x)
  have he : (∫ x, f x ∂μM) = ∫ x : K, augPair W g x (u x) (formVec4 W Ψ x) ∂μK := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx => by simp only [f,dite_eq_right hx,map_zero,zero_apply]),
      ← integral_subtype_comap hcompact.isClosed.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [f,dite_eq_left x.property]
  rw [← he] at hzero
  convert hzero using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only [f,Ψ]
    rw [formVec4_signatureTupleCutoff,map_smul,smul_eq_mul]

end IndexTheory
end
