import IndexTheory.Geometry.SignatureOperatorGraph
import IndexTheory.Geometry.WhitneyAugmentedPairing
import IndexTheory.Analysis.SmoothInteriorTests

/-! # Interior test separation in the physical Whitney image -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
local notation "Sections" => K →ᵇ Whitney.FormFibre4 W.n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
private local instance sepFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance sepFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))

omit [T2Space M] [SigmaCompactSpace M] in
/-- A vector in a closed smooth graph still lies, at every point, in the actual finite-dimensional
value space of that smooth domain. This retains chirality when the domain is chiral. -/
theorem exists_form_value_of_mem_squaredGraphClosure
    (A : Submodule ℝ FormsM) {u v : Sections}
    (huv : (u, v) ∈ (A.map (squaredSignatureGraph W K g o)).topologicalClosure) (x : K) :
    ∃ Φ ∈ A, formVec4 W Φ x = u x := by
  let e : (Sections × Sections) →L[ℝ] Whitney.FormFibre4 W.n :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousLinearMap.fst ℝ _ _)
  let S := A.map (squaredSignatureGraph W K g o)
  let : FiniteDimensional ℝ (Whitney.FormFibre4 W.n) := sepFinDimFibre W.n
  let : FiniteDimensional ℝ (S.map e.toLinearMap) :=
    FiniteDimensional.of_injective (S.map e.toLinearMap).subtype Subtype.val_injective
  have hv := S.topologicalClosure_map e ⟨(u, v), huv, rfl⟩
  rw [(S.map e.toLinearMap).closed_of_finiteDimensional.submodule_topologicalClosure_eq] at hv
  obtain ⟨p, ⟨Φ, hΦ, rfl⟩, he⟩ := hv
  exact ⟨Φ, hΦ, he⟩

/-- Smooth interior tests separate continuous Whitney sections that belong pointwise to the
physical value space of the tested forms. No density in the full auxiliary Whitney fibre is assumed. -/
theorem eq_zero_of_physical_smooth_interior_tests
    (A : Submodule ℝ FormsM) (u : Sections)
    (hK : K ⊆ closure (_root_.interior K))
    (hphysical : ∀ x : K, ∃ Φ ∈ A, formVec4 W Φ x = u x)
    (htest : ∀ Φ ∈ A, ∀ χ : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ →
      HasCompactSupport χ → tsupport χ ⊆ _root_.interior K →
        (∫ x, χ x * augPair W g x (if hx : x ∈ K then u ⟨x, hx⟩ else 0)
          (formVec4 W Φ x) ∂μM) = 0) : u = 0 := by
  let := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 4) (M := M) g
  let := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 4) (M := M) g
  apply BoundedContinuousFunction.ext
  intro x
  obtain ⟨Φ, hΦ, he⟩ := hphysical x
  let f : M → ℝ := fun y => augPair W g y
    (if hy : y ∈ K then u ⟨y, hy⟩ else 0) (formVec4 W Φ y)
  have hf : ContinuousOn f K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun y : K => augPair W g y (u y) (W.formRestriction4 K Φ y)) :=
      (((continuous_augPair W g).comp continuous_subtype_val).clm_apply u.continuous).clm_apply
        (W.formRestriction4 K Φ).continuous
    convert hc using 1
    ext y
    change augPair W g y (if hy : (y : M) ∈ K then u ⟨y, hy⟩ else 0)
      (formVec4 W Φ y) = _
    rw [dite_eq_left y.property]
    rfl
  have hz := hf.eq_zero_of_smooth_interior_tests (𝓡 4) hK (htest Φ hΦ)
  have hx := hz x.property
  change f x = 0 at hx
  dsimp only [f] at hx
  rw [dite_eq_left x.property, he] at hx
  by_contra hn
  exact (ne_of_gt (augPair_pos W g x hn)) hx

end IndexTheory
