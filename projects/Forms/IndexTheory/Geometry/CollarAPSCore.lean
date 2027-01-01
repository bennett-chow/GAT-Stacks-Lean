import IndexTheory.Geometry.CollarColumnAPS
import IndexTheory.Geometry.CollarColumnStrong
import IndexTheory.Geometry.WhitneyAugmentedPairing
import IndexTheory.Analysis.KernelOperatorBCF
import IndexTheory.Geometry.SignatureOperatorGraph

/-!
# Smooth APS cores for the squared signature operator

The core consists of the actual Whitney restrictions of smooth forms in a fixed chirality,
with the complementary spectral boundary conditions for the squared signature operator.
-/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped BoundedContinuousFunction Manifold ContDiff

namespace IndexTheory
namespace Collar

section PullLinear
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)

/-- The cut-off pullback to a collar is linear in the differential form. -/
def collarPullLinear (k : ℕ) : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ]
    DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) k where
  toFun := collarPull c χ hχ
  map_add' := by
    intro α β
    apply ContMDiffSection.ext
    intro p
    by_cases hp : p ∈ c.source
    · simp only [DifferentialForm.add_apply, collarPull_apply_of_mem c χ hχ _ hp]
      ext v
      simp [mul_add]
    · have hz : χ p = 0 := by
        by_contra hn
        exact hp (hχ (subset_tsupport χ hn))
      rw [collarPull_apply_of_eq_zero c χ hχ _ hz, DifferentialForm.add_apply,
        collarPull_apply_of_eq_zero c χ hχ _ hz, collarPull_apply_of_eq_zero c χ hχ _ hz,
        add_zero]
  map_smul' := by
    intro r α
    apply ContMDiffSection.ext
    intro p
    by_cases hp : p ∈ c.source
    · simp only [RingHom.id_apply, DifferentialForm.smul_apply,
        collarPull_apply_of_mem c χ hχ _ hp]
      ext v
      simp [mul_left_comm]
    · have hz : χ p = 0 := by
        by_contra hn
        exact hp (hχ (subset_tsupport χ hn))
      rw [collarPull_apply_of_eq_zero c χ hχ _ hz, DifferentialForm.smul_apply,
        collarPull_apply_of_eq_zero c χ hχ _ hz, smul_zero]


local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4
local notation "FormsC" => DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4

/-- Linear cut-off pullback of the complete form tuple. -/
private def collarPullTupleLinear : FormsM →ₗ[ℝ] FormsC :=
  (collarPullLinear c χ hχ 0).prodMap ((collarPullLinear c χ hχ 1).prodMap
    ((collarPullLinear c χ hχ 2).prodMap ((collarPullLinear c χ hχ 3).prodMap
      (collarPullLinear c χ hχ 4))))

@[simp] private theorem collarPullTupleLinear_apply (Φ : FormsM) :
    collarPullTupleLinear c χ hχ Φ = collarPullT c χ hχ Φ := rfl

end PullLinear

section Domain
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)

local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4
local notation "FormsC" => DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4
local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3

private def slicePairLinear (ξ : FormsY) : FormsC →ₗ[ℝ] ℝ where
  toFun Φ := pair4 h (slices4 0 Φ) ξ
  map_add' Φ Ψ := by rw [slices4_add, pair4_comm, pair4_add_right, pair4_comm h ξ,
    pair4_comm h ξ]
  map_smul' r Φ := by
    change pair4 h (slices4 0 (r • Φ)) ξ = r • pair4 h (slices4 0 Φ) ξ
    rw [show slices4 0 (r • Φ) = r • slices4 0 Φ by
      simp only [slices4, Prod.smul_fst, Prod.smul_snd, slice_smul, Prod.smul_mk, smul_neg],
      pair4_smul_left, smul_eq_mul]

private def normalPairLinear (ξ : FormsY) : FormsC →ₗ[ℝ] ℝ where
  toFun Φ := pair4 h ξ (normals4 0 Φ)
  map_add' Φ Ψ := by
    have hnorm : normals4 0 (Φ + Ψ) = normals4 0 Φ + normals4 0 Ψ := by
      simp only [normals4, Prod.fst_add, Prod.snd_add, normal_add, slice_add, neg_add, Prod.mk_add_mk]
    rw [hnorm, pair4_add_right]
  map_smul' r Φ := by
    have hn {k : ℕ} (a : DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) :
        normal (r • a) = r • normal a := by
      apply ContMDiffSection.ext
      intro p
      ext v
      rfl
    have hnorm : normals4 0 (r • Φ) = r • normals4 0 Φ := by
      simp only [normals4, Prod.smul_fst, Prod.smul_snd, hn, slice_smul, Prod.smul_mk, smul_neg]
    rw [hnorm, pair4_comm, pair4_smul_left, pair4_comm h (normals4 0 Φ)]
    rfl

/-- The smooth domain of the squared APS operator for a spectral cutoff `Λ`: the boundary
value has no `Λ` modes, and the normal component of `DΦ` has no complementary modes. -/
def apsSquaredDomain (Λ : Set ℝ) : Submodule ℝ FormsM := by
  classical
  exact ⨅ (ξ : FormsY) (lam : ℝ) (_ : IsBEigen h oY ξ lam),
    (if lam ∈ Λ then LinearMap.ker ((slicePairLinear h ξ).comp (collarPullTupleLinear c χ hχ))
    else LinearMap.ker ((normalPairLinear h ξ).comp
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac.comp
        (collarPullTupleLinear c χ hχ))))

/-- Membership in the squared APS domain, without implementation projections. -/
theorem mem_apsSquaredDomain (Λ : Set ℝ) (Φ : FormsM) :
    Φ ∈ apsSquaredDomain h oY c χ hχ Λ ↔
      ∀ ξ lam, IsBEigen h oY ξ lam →
        (lam ∈ Λ → pair4 h (slices4 0 (collarPullT c χ hχ Φ)) ξ = 0) ∧
        (lam ∉ Λ → pair4 h ξ (normals4 0
          ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
            (collarPullT c χ hχ Φ))) = 0) := by
  simp only [apsSquaredDomain, Submodule.mem_iInf]
  constructor
  · intro H ξ lam hξ
    have H' := H ξ lam hξ
    by_cases hlam : lam ∈ Λ
    · simp only [hlam, ↓reduceIte, LinearMap.mem_ker, LinearMap.comp_apply,
        slicePairLinear, collarPullTupleLinear_apply] at H'
      exact ⟨fun _ => H', fun hn => (hn hlam).elim⟩
    · simp only [hlam, ↓reduceIte, LinearMap.mem_ker, LinearMap.comp_apply,
        normalPairLinear, collarPullTupleLinear_apply] at H'
      exact ⟨fun hn => (hlam hn).elim, fun _ => H'⟩
  · intro H ξ lam hξ
    by_cases hlam : lam ∈ Λ
    · simp only [hlam, ↓reduceIte, LinearMap.mem_ker, LinearMap.comp_apply]
      exact (H ξ lam hξ).1 hlam
    · simp only [hlam, ↓reduceIte, LinearMap.mem_ker, LinearMap.comp_apply]
      exact (H ξ lam hξ).2 hlam


/-- A form tuple which vanishes on an open neighborhood of the boundary satisfies every
spectral cutoff version of the squared APS boundary conditions. -/
theorem mem_apsSquaredDomain_of_vanishes (Λ : Set ℝ) (Φ : FormsM)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hboundary : ∀ y, (y, 0) ∈ U)
    (hΦ : TupleVanishesOn (collarPullT c χ hχ Φ) U) :
    Φ ∈ apsSquaredDomain h oY c χ hχ Λ := by
  have h0 : TupleVanishesOn (collarPullT c χ hχ Φ) {p | p.2 = 0} := by
    intro p hp
    change p.2 = 0 at hp
    exact hΦ p (by simpa only [← hp, Prod.mk.eta] using hboundary p.1)
  have hd := hΦ.dirac (productMetric h) (timeFirstOrientation h oY) hU
  have hd0 : TupleVanishesOn
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ Φ)) {p | p.2 = 0} := by
    intro p hp
    change p.2 = 0 at hp
    exact hd p (by simpa only [← hp, Prod.mk.eta] using hboundary p.1)
  rw [mem_apsSquaredDomain]
  intro ξ lam _
  constructor
  · intro _
    rw [(slices4_normals4_eq_zero_of_vanishes h0).1]
    simp [pair4, metricFormL2Inner]
  · intro _
    rw [(slices4_normals4_eq_zero_of_vanishes hd0).2, pair4_comm]
    simp [pair4, metricFormL2Inner]


/-- A tuple supported in a closed set disjoint from the boundary belongs to every squared
APS domain. This supplies all compactly supported interior test forms. -/
theorem mem_apsSquaredDomain_of_support (Λ : Set ℝ) (Φ : FormsM)
    {F : Set M} (hF : IsClosed F) (hΦ : TupleVanishesOn Φ Fᶜ)
    (hsource : ∀ y, (y, 0) ∈ c.source) (hboundary : ∀ y, c (y, 0) ∉ F) :
    Φ ∈ apsSquaredDomain h oY c χ hχ Λ := by
  let U : Set (Y × ℝ) := c.source ∩ c ⁻¹' Fᶜ
  have hU : IsOpen U :=
    c.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_source hF.isOpen_compl
  apply mem_apsSquaredDomain_of_vanishes h oY c χ hχ Λ Φ hU
    (fun y => ⟨hsource y, hboundary y⟩)
  intro p hp
  obtain ⟨h0, h1, h2, h3, h4⟩ := hΦ (c p) hp.2
  have hz {k : ℕ} (α : DifferentialForm 𝓘(ℝ, E) M k) (hα : α (c p) = 0) :
      collarPull c χ hχ α p = 0 := by
    rw [collarPull_apply_of_mem c χ hχ α hp.1, hα]
    change χ p • (0 : TangentSpace (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) p [⋀^Fin k]→L[ℝ] ℝ) = 0
    exact smul_zero _
  exact ⟨hz Φ.1 h0, hz Φ.2.1 h1, hz Φ.2.2.1 h2, hz Φ.2.2.2.1 h3, hz Φ.2.2.2.2 h4⟩

end Domain

section APSCore
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Whitney.Data E M) (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)

/-- The positive smooth APS graph core for `D⁻D⁺` on `K`. -/
def apsPlusCore : Submodule ℝ ((K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)) :=
  Submodule.map (squaredSignatureGraph W K g o)
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0))

/-- The negative smooth APS graph core for `D⁺D⁻` on `K`, with the adjoint cutoff at zero. -/
def apsMinusCore : Submodule ℝ ((K →ᵇ Whitney.FormFibre4 W.n) × (K →ᵇ Whitney.FormFibre4 W.n)) :=
  Submodule.map (squaredSignatureGraph W K g o)
    ((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0))


local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4

/-- Positive interior test forms belong to the positive APS core. -/
theorem squaredSignatureGraph_mem_apsPlusCore_of_support (Φ : FormsM)
    (hplus : Φ ∈ (signatureComplex4 g o).plus) {F : Set M} (hF : IsClosed F)
    (hΦ : TupleVanishesOn Φ Fᶜ) (hsource : ∀ y, (y, 0) ∈ c.source)
    (hboundary : ∀ y, c (y, 0) ∉ F) :
    squaredSignatureGraph W K g o Φ ∈ apsPlusCore W K g o h oY c χ hχ :=
  ⟨Φ, ⟨hplus, mem_apsSquaredDomain_of_support h oY c χ hχ (Ici 0) Φ
    hF hΦ hsource hboundary⟩, rfl⟩

/-- Negative interior test forms belong to the adjoint APS core. -/
theorem squaredSignatureGraph_mem_apsMinusCore_of_support (Φ : FormsM)
    (hminus : Φ ∈ (signatureComplex4 g o).minus) {F : Set M} (hF : IsClosed F)
    (hΦ : TupleVanishesOn Φ Fᶜ) (hsource : ∀ y, (y, 0) ∈ c.source)
    (hboundary : ∀ y, c (y, 0) ∉ F) :
    squaredSignatureGraph W K g o Φ ∈ apsMinusCore W K g o h oY c χ hχ :=
  ⟨Φ, ⟨hminus, mem_apsSquaredDomain_of_support h oY c χ hχ (Iio 0) Φ
    hF hΦ hsource hboundary⟩, rfl⟩

end APSCore
end Collar
end IndexTheory
