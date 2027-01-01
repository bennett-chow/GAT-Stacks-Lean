import IndexTheory.DeRham.FundamentalClassNaturality

/-! # Diffeomorphism invariance of the smooth singular cup pairing

The actual pullback on smooth singular cohomology preserves the cup product. Together with
Kronecker naturality and naturality of the analytic fundamental class, this shows that an
orientation-preserving diffeomorphism induces an isometry of the middle cup-product forms on
compact oriented four-manifolds. Their signatures therefore agree.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section SmoothMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- Pullback by a smooth map preserves the smooth singular cup product in all degrees. -/
theorem smoothCohomologyMap_cup (f : M → N) (hf : ContMDiff I J ∞ f)
    (p q k : ℕ) (hk : p + q = k)
    (a : smoothSingularCohomology J N p) (b : smoothSingularCohomology J N q) :
    smoothCohomologyMap f hf k (smoothCohomologyCup p q k hk a b) =
      smoothCohomologyCup p q k hk (smoothCohomologyMap f hf p a)
        (smoothCohomologyMap f hf q b) := by
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective p a
  obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective q b
  rw [smoothCohomologyCup_smoothCocycleClass, smoothCohomologyMap_smoothCocycleClass,
    smoothCohomologyMap_smoothCocycleClass, smoothCohomologyMap_smoothCocycleClass,
    smoothCohomologyCup_smoothCocycleClass]
  congr 1

/-- Pulling back both cup-pairing inputs is dual to pushing forward the homology class. -/
theorem cupPairing_smoothCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f)
    (μ : smoothSingularHomology I M 4) (a b : smoothSingularCohomology J N 2) :
    cupPairing μ (smoothCohomologyMap f hf 2 a) (smoothCohomologyMap f hf 2 b) =
      cupPairing (smoothHomologyMap f hf 4 μ) a b := by
  rw [cupPairing_apply, cupPairing_apply]
  change kroneckerPairing I M 4
      (smoothCohomologyCup 2 2 4 rfl (smoothCohomologyMap f hf 2 a)
        (smoothCohomologyMap f hf 2 b)) μ = _
  rw [← smoothCohomologyMap_cup]
  obtain ⟨α, hα⟩ := smoothCocycleClass_surjective 4 (smoothCohomologyCup 2 2 4 rfl a b)
  change kroneckerPairing I M 4
      (smoothCohomologyMap f hf 4 (smoothCohomologyCup 2 2 4 rfl a b)) μ =
    kroneckerPairing J N 4 (smoothCohomologyCup 2 2 4 rfl a b) (smoothHomologyMap f hf 4 μ)
  rw [← hα, smoothCohomologyMap_smoothCocycleClass]
  have hpb : smoothPullbackCocycle f hf 4 α = smoothCocyclesPullback f hf 4 α := by
    apply Subtype.ext
    rfl
  rw [hpb]
  simpa only [homCohomologyMap_smoothCocycleClass] using
    kroneckerPairing_smoothCohomologyMap f hf 4 (smoothCocycleClass 4 α) μ

end SmoothMaps

section FourManifolds

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type u} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N]
  (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
  (oM : ManifoldOrientation I M 4) (oN : ManifoldOrientation J N 4)
  (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : Φ.preservesOrientation oM oN)

include hΦ

/-- An oriented diffeomorphism preserves the cup pairing on the analytic fundamental class. -/
theorem cupPairing_deRhamTopFundamentalClass_diffeomorph
    (a b : smoothSingularCohomology J N 2) :
    cupPairing (deRhamTopFundamentalClass gM oM)
        (smoothCohomologyMap Φ Φ.contMDiff 2 a) (smoothCohomologyMap Φ Φ.contMDiff 2 b) =
      cupPairing (deRhamTopFundamentalClass gN oN) a b := by
  rw [cupPairing_smoothCohomologyMap,
    smoothHomologyMap_deRhamTopFundamentalClass gM gN oM oN Φ hΦ]

/-- The actual smooth cohomology pullback of an oriented diffeomorphism is an isometry of
the quadratic forms defined by the middle cup-product pairings. -/
def cupPairingDiffeomorphIsometry :
    QuadraticMap.IsometryEquiv
      (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass gN oN)))
      (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass gM oM))) :=
  isometryEquivOfBilin (smoothCohomologyEquivOfDiffeomorph Φ 2)
    (cupPairing_deRhamTopFundamentalClass_diffeomorph gM gN oM oN Φ hΦ)

@[simp]
theorem cupPairingDiffeomorphIsometry_apply (a : smoothSingularCohomology J N 2) :
    cupPairingDiffeomorphIsometry gM gN oM oN Φ hΦ a =
      smoothCohomologyMap Φ Φ.contMDiff 2 a := rfl

/-- The smooth singular cup-product signature is invariant under oriented diffeomorphism. -/
theorem cupPairing_signature_eq_of_diffeomorph :
    (sigPos (LinearMap.BilinMap.toQuadraticMap
        (cupPairing (deRhamTopFundamentalClass gM oM))) : ℝ) -
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        (cupPairing (deRhamTopFundamentalClass gM oM))) =
    (sigPos (LinearMap.BilinMap.toQuadraticMap
        (cupPairing (deRhamTopFundamentalClass gN oN))) : ℝ) -
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        (cupPairing (deRhamTopFundamentalClass gN oN))) := by
  have h : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass gM oM)))
      (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamTopFundamentalClass gN oN))) :=
    ⟨(cupPairingDiffeomorphIsometry gM gN oM oN Φ hΦ).symm⟩
  rw [h.sigPos_eq, h.sigNeg_eq]

end FourManifolds

end IndexTheory.DeRham
