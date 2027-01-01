/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CoarseFamilyEntry
import RicciFlow.CheegerJiangNaber.Transformation.IntrinsicEllipsoidDescent
import RicciFlow.CheegerJiangNaber.Necks.CoordinateDensity
import RicciFlow.Analysis.Order.UncoveredScaleDescent
import RicciFlow.Geometry.Comparison.RicciScale

/-! Actual inverse-ellipsoid covering from an explicit geometric coordinate-density input. -/

noncomputable section
open Set Manifold Matrix WithLp
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Actual inverse ellipsoids cover the small coordinate ball once the
explicit geometric density input is supplied. Coarse entry, the admissible
next scale, its dimensional budget and the no-minimum descent are proved. -/
theorem inverseEllipsoids_cover_of_coordinate_density
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ ε ℓ : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ) (hkn : k ≤ Module.finrank ℝ E)
    {ι : Type*} (c : ι → M) (ρ : ι → ℝ)
    (F : ∀ i, PositiveNormalizedSplittingFamily g u (c i) (ρ i) ε)
    (i₀ : ι) (hbase : c i₀ = p)
    (hℓ : 0 < ℓ) (hfloor : ∀ i, ℓ ≤ ρ i)
    (hδ : δ ≤ coarseNormalizationTolerance (Module.finrank ℝ E) k (1 / 4) 1)
    (hsmall : ε ≤ ellipsoidDescentTolerance (Module.finrank ℝ E))
    (hdensity : HasNormalizedCoordinateDensity u p c ρ F) :
    Metric.ball (coordinateValue u p) (1 / 8) ⊆
      ⋃ i, ((F i).matrix (ρ i)).inverseEllipsoid (coordinateValue u (c i)) (ρ i) := by
  let A : ι → ℝ → Set (EuclideanSpace ℝ (Fin k)) := fun i s =>
    ((F i).matrix s).inverseEllipsoid (coordinateValue u (c i)) s
  change Metric.ball (coordinateValue u p) (1 / 8) ⊆ ⋃ i, A i (ρ i)
  apply Set.subset_iUnion_of_uncovered_scale_contraction A ρ
    (R := 1 / 4) (q := 1 / 4) hℓ hfloor (by norm_num) (by norm_num)
  · intro w hw hnot
    let F₀ : PositiveNormalizedSplittingFamily g u p (ρ i₀) ε := hbase ▸ F i₀
    have hmat (s : ℝ) : F₀.matrix s = (F i₀).matrix s := by cases hbase; rfl
    have hRic₁ := ricciBoundedBelow_of_scaled_le_one g hκ hκ1 hRic
    rcases F₀.initial_or_quarter_scale_entry hg hRic₁ h hδ (coordinateValue u p) hw with
      hcovered | ⟨hr, hentered⟩
    · exact False.elim (hnot i₀ (by simpa only [A, hmat, hbase] using hcovered))
    · exact ⟨i₀, 1 / 4, hr, le_rfl, by simpa only [A, hmat, hbase] using hentered⟩
  · intro w hw hnot i S hρS hS1 hentered
    obtain ⟨j, hxy, hρj, hcoord⟩ := hdensity w hw hnot i S hρS hS1 hentered
    have hS : 0 < S := (F i).radius_pos.trans_le hρS
    have hnext := (F i).initial_or_quarter_entry_of_neck_close_intrinsic hg hκ hκ1 hRic
      (F j) hkn hS hS1 hρS hρj hxy hsmall (coordinateValue u (c j)) w hcoord
    rcases hnext with hcovered | ⟨hρq, henteredq⟩
    · exact False.elim (hnot j hcovered)
    · exact ⟨j, S / 4, hρq, by linarith, henteredq, le_of_eq (by ring)⟩

end CheegerJiangNaber
