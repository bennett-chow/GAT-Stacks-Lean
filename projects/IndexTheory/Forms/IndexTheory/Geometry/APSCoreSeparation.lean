import IndexTheory.Geometry.SignatureInteriorTests
import IndexTheory.Geometry.CollarAPSCore
import IndexTheory.Geometry.ProductNeckDenseInterior
import Mathlib.LinearAlgebra.Projection

/-! # Pointwise annihilators and separation for the actual APS cores -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar

private theorem exists_graph_value_annihilator
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ ((X →ᵇ V) × (X →ᵇ V))) :
    ∃ N : X → V →L[ℝ] V, ∀ x v, N x v = 0 ↔ ∃ p ∈ S, p.1 x = v := by
  have hx (x : X) : ∃ L : V →L[ℝ] V,
      L.ker = S.map (((BoundedContinuousFunction.evalCLM ℝ x).comp
        (ContinuousLinearMap.fst ℝ _ _)).toLinearMap) := by
    let P := S.map (((BoundedContinuousFunction.evalCLM ℝ x).comp
      (ContinuousLinearMap.fst ℝ _ _)).toLinearMap)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
    exact ⟨(Q.projection P hQ.symm).toContinuousLinearMap, Submodule.ker_projection hQ.symm⟩
  choose N hN using hx
  refine ⟨N, fun x v => ?_⟩
  change v ∈ (N x).ker ↔ _
  rw [hN x]
  rfl

variable {M Y : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance annFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance annFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "μK" => Measure.comap (Subtype.val : K → M)
  (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)

include hε hsrc hside hfr in
/-- The positive APS core has pointwise annihilators whose kernel is exactly its physical
value space; its tests separate all continuous sections in that space. -/
theorem exists_annihilator_apsPlusCore :
    ∃ N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n,
      (∀ x v, N x v = 0 ↔ ∃ p ∈ apsPlusCore W K g o h oY c χ hχ, p.1 x = v) ∧
      ∀ u : K →ᵇ Whitney.FormFibre4 W.n, (∀ x, N x (u x) = 0) →
        (∀ p ∈ apsPlusCore W K g o h oY c χ hχ,
          (∫ x : K, augPair W g x (u x) (p.1 x) ∂μK) = 0) → u = 0 := by
  obtain ⟨N, hN⟩ := exists_graph_value_annihilator (apsPlusCore W K g o h oY c χ hχ)
  refine ⟨N, hN, fun u hu htests => ?_⟩
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hd := closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr
  apply eq_zero_of_plus_interior_tests W K g o u (by rw [hd])
  · intro x
    obtain ⟨p, ⟨Φ, hΦ, rfl⟩, he⟩ := (hN x (u x)).mp (hu x)
    exact ⟨Φ, hΦ.1, he⟩
  · intro Ψ hΨ F hF hFK hΨF
    have hs (y : Y) : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _, by constructor <;> linarith⟩
    have hb (y : Y) : c (y, 0) ∉ F := by
      have hy : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact ⟨y, rfl⟩
      exact fun hyF => hy.2 (hFK hyF)
    have hmem := squaredSignatureGraph_mem_apsPlusCore_of_support W K g o h oY c χ hχ
      Ψ hΨ hF.isClosed hΨF hs hb
    have hz := htests (squaredSignatureGraph W K g o Ψ) hmem
    change (∫ x : K, augPair W g x (u x) (formVec4 W Ψ x) ∂μK) = 0 at hz
    convert hz using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (augPair_formVec4 W g x (u x) Ψ).symm

include hε hsrc hside hfr in
/-- The complementary negative APS core has the same physical-space separation property. -/
theorem exists_annihilator_apsMinusCore :
    ∃ N : K → Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n,
      (∀ x v, N x v = 0 ↔ ∃ p ∈ apsMinusCore W K g o h oY c χ hχ, p.1 x = v) ∧
      ∀ u : K →ᵇ Whitney.FormFibre4 W.n, (∀ x, N x (u x) = 0) →
        (∀ p ∈ apsMinusCore W K g o h oY c χ hχ,
          (∫ x : K, augPair W g x (u x) (p.1 x) ∂μK) = 0) → u = 0 := by
  obtain ⟨N, hN⟩ := exists_graph_value_annihilator (apsMinusCore W K g o h oY c χ hχ)
  refine ⟨N, hN, fun u hu htests => ?_⟩
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hd := closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr
  apply eq_zero_of_minus_interior_tests W K g o u (by rw [hd])
  · intro x
    obtain ⟨p, ⟨Φ, hΦ, rfl⟩, he⟩ := (hN x (u x)).mp (hu x)
    exact ⟨Φ, hΦ.1, he⟩
  · intro Ψ hΨ F hF hFK hΨF
    have hs (y : Y) : (y, (0 : ℝ)) ∈ c.source := hsrc ⟨mem_univ _, by constructor <;> linarith⟩
    have hb (y : Y) : c (y, 0) ∉ F := by
      have hy : c (y, 0) ∈ frontier K := by
        rw [frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr]
        exact ⟨y, rfl⟩
      exact fun hyF => hy.2 (hFK hyF)
    have hmem := squaredSignatureGraph_mem_apsMinusCore_of_support W K g o h oY c χ hχ
      Ψ hΨ hF.isClosed hΨF hs hb
    have hz := htests (squaredSignatureGraph W K g o Ψ) hmem
    change (∫ x : K, augPair W g x (u x) (formVec4 W Ψ x) ∂μK) = 0 at hz
    convert hz using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (augPair_formVec4 W g x (u x) Ψ).symm
end IndexTheory.Collar
