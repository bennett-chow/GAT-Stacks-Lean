import IndexTheory.DeRham.DeRhamFundamentalClass
import IndexTheory.Integration.TopFormChangeVariables

/-! # Naturality of the analytic fundamental class

An orientation-preserving diffeomorphism sends the analytic fundamental class to the target
class. The proof uses naturality of the actual smooth singular Kronecker pairing, naturality of
the de Rham homomorphism, and the change-of-variables theorem for integration. The source and
target metrics are arbitrary. An orientation-reversing diffeomorphism negates the class.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Pullback

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type v} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type w} [TopologicalSpace N] [ChartedSpace G N]

private theorem homCohomologyMap_eq_smoothCohomologyPullback
    (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    homCohomologyMap f hf k = smoothCohomologyPullback f hf k := by
  apply LinearMap.ext
  intro c
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective k c
  rw [homCohomologyMap_smoothCocycleClass, smoothCohomologyPullback_smoothCocycleClass]
  congr 1

end Pullback

section Naturality

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type u} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ}

/-- An orientation-preserving diffeomorphism carries the analytic fundamental class to the
target class, independently of the two metrics. -/
theorem smoothHomologyMap_deRhamTopFundamentalClass
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    (oM : ManifoldOrientation I M (n + 1)) (oN : ManifoldOrientation J N (n + 1))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : Φ.preservesOrientation oM oN) :
    smoothHomologyMap Φ Φ.contMDiff (n + 1) (deRhamTopFundamentalClass gM oM) =
      deRhamTopFundamentalClass gN oN := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [oM.dimension_eq]; omega)
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (by rw [oN.dimension_eq]; omega)
  apply smoothSingularHomology_ext_of_deRham
  intro η
  rw [← kroneckerPairing_smoothCohomologyMap, homCohomologyMap_eq_smoothCohomologyPullback,
    ← deRhamHom_naturality, pullbackCohomologyMap_closedFormToDeRham,
    kroneckerPairing_deRhamTopFundamentalClass, kroneckerPairing_deRhamTopFundamentalClass]
  exact integralTopForm_pullback gM gN Φ oM oN hΦ η

/-- The inverse of an orientation-preserving diffeomorphism carries the target class back
to the source class. -/
theorem smoothHomologyMap_symm_deRhamTopFundamentalClass
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    (oM : ManifoldOrientation I M (n + 1)) (oN : ManifoldOrientation J N (n + 1))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : Φ.preservesOrientation oM oN) :
    smoothHomologyMap Φ.symm Φ.symm.contMDiff (n + 1) (deRhamTopFundamentalClass gN oN) =
      deRhamTopFundamentalClass gM oM :=
  smoothHomologyMap_deRhamTopFundamentalClass gN gM oN oM Φ.symm
    (Diffeomorph.preservesOrientation_symm hΦ)

/-- An orientation-reversing diffeomorphism sends the analytic fundamental class to the
negative of the target class. -/
theorem smoothHomologyMap_deRhamTopFundamentalClass_of_reversesOrientation
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric J N)
    (oM : ManifoldOrientation I M (n + 1)) (oN : ManifoldOrientation J N (n + 1))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : Φ.preservesOrientation oM oN.opposite) :
    smoothHomologyMap Φ Φ.contMDiff (n + 1) (deRhamTopFundamentalClass gM oM) =
      -deRhamTopFundamentalClass gN oN := by
  rw [smoothHomologyMap_deRhamTopFundamentalClass gM gN oM oN.opposite Φ hΦ,
    deRhamTopFundamentalClass_opposite]

end Naturality

end IndexTheory.DeRham
