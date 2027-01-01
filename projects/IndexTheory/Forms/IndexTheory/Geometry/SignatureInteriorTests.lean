import IndexTheory.Geometry.SignatureInteriorSeparation
import IndexTheory.Geometry.SignatureTupleCutoff

/-! # Actual chiral interior forms separate physical continuous sections -/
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
local notation "μK" => Measure.comap (Subtype.val : K → M) μM

private theorem pair_integral_zeroExtension (Ψ : FormsM) (u : Sections) :
    (∫ x, fibrePair4 W g Ψ x (if hx : x ∈ K then u ⟨x, hx⟩ else 0) ∂μM) =
      ∫ x : K, fibrePair4 W g Ψ x (u x) ∂μK := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let f : M → ℝ := fun x => fibrePair4 W g Ψ x
    (if hx : x ∈ K then u ⟨x, hx⟩ else 0)
  change (∫ x, f x ∂μM) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (fun x hx => by simp only [f, dite_eq_right hx, map_zero]),
    ← integral_subtype_comap hK.isClosed.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [f, dite_eq_left x.property]

private theorem eq_zero_of_interior_tests
    (A : Submodule ℝ FormsM)
    (hcut : ∀ χ : M → ℝ, ∀ hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ,
      ∀ Φ ∈ A, signatureTupleCutoff χ hχ Φ ∈ A)
    (u : Sections) (hK : K ⊆ closure (_root_.interior K))
    (hphysical : ∀ x : K, ∃ Φ ∈ A, formVec4 W Φ x = u x)
    (htest : ∀ Ψ ∈ A, ∀ F : Set M, IsCompact F → F ⊆ _root_.interior K →
      TupleVanishesOn Ψ Fᶜ → (∫ x : K, fibrePair4 W g Ψ x (u x) ∂μK) = 0) : u = 0 := by
  apply eq_zero_of_physical_smooth_interior_tests W K g A u hK hphysical
  intro Φ hΦ χ hχ hχc hχK
  let Ψ := signatureTupleCutoff χ hχ Φ
  have hz := htest Ψ (hcut χ hχ Φ hΦ) (tsupport χ) hχc.isCompact hχK
    (signatureTupleCutoff_vanishes χ hχ Φ)
  rw [← pair_integral_zeroExtension W K g Ψ u] at hz
  convert hz using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change χ x * augPair W g x (if hx : x ∈ K then u ⟨x, hx⟩ else 0) (formVec4 W Φ x) =
      fibrePair4 W g Ψ x (if hx : x ∈ K then u ⟨x, hx⟩ else 0)
    rw [← augPair_formVec4 W g x _ Ψ, formVec4_signatureTupleCutoff,
      map_smul, smul_eq_mul]

/-- Positive interior APS test forms separate continuous sections in the positive physical
value space. The inherited measure is the actual Riemannian measure on the compact domain. -/
theorem eq_zero_of_plus_interior_tests
    (u : Sections) (hK : K ⊆ closure (_root_.interior K))
    (hphysical : ∀ x : K, ∃ Φ ∈ (signatureComplex4 g o).plus, formVec4 W Φ x = u x)
    (htest : ∀ Ψ ∈ (signatureComplex4 g o).plus, ∀ F : Set M,
      IsCompact F → F ⊆ _root_.interior K → TupleVanishesOn Ψ Fᶜ →
        (∫ x : K, fibrePair4 W g Ψ x (u x) ∂μK) = 0) : u = 0 :=
  eq_zero_of_interior_tests W K g (signatureComplex4 g o).plus
    (signatureTupleCutoff_mem_plus g o) u hK hphysical htest

/-- The complementary negative interior APS tests give the same separation. -/
theorem eq_zero_of_minus_interior_tests
    (u : Sections) (hK : K ⊆ closure (_root_.interior K))
    (hphysical : ∀ x : K, ∃ Φ ∈ (signatureComplex4 g o).minus, formVec4 W Φ x = u x)
    (htest : ∀ Ψ ∈ (signatureComplex4 g o).minus, ∀ F : Set M,
      IsCompact F → F ⊆ _root_.interior K → TupleVanishesOn Ψ Fᶜ →
        (∫ x : K, fibrePair4 W g Ψ x (u x) ∂μK) = 0) : u = 0 :=
  eq_zero_of_interior_tests W K g (signatureComplex4 g o).minus
    (signatureTupleCutoff_mem_minus g o) u hK hphysical htest
end IndexTheory
