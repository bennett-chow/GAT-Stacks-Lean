/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Nonnegative integrals on the same pointed limit

Canonical actual metric convergence and locally bounded density convergence
give the full extended lower-semicontinuity inequality. Compact exhaustion
retains arbitrarily large positive tails without a finiteness assumption.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- Actual nonnegative density integrals are lower semicontinuous along
canonical pointed metric convergence. No completeness, tightness, finite
mass, positive dimension or bound on the entire source integral is required. -/
theorem PointedRiemannianConvergenceMaps.lintegral_le_liminf_of_locally_bounded
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞}
    (hbound : ∀ K : Set P.M, IsCompact K → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ᶠ i in atTop, ∀ x ∈ K, fs (phi i) (Phi.map i x) ≤ B)
    (hlim : ∀ x, Tendsto (fun i => fs (phi i) (Phi.map i x)) atTop (𝓝 (f x))) :
    (∫⁻ y, f y ∂riemannianVolumeMeasure I P.M P.metric) ≤
      liminf (fun i => ∫⁻ y, fs (phi i) y
        ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
  have hlocal (K : Set P.M) (hK : IsCompact K) :
      (∫⁻ y in K, f y ∂riemannianVolumeMeasure I P.M P.metric) ≤
        liminf (fun i => ∫⁻ y, fs (phi i) y
          ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
    obtain ⟨B, hB, hb⟩ := hbound K hK
    have hc := Phi.tendsto_setLIntegral_image C hcanonical hK fs hmeas hB hb
      (fun x _ => hlim x)
    rw [← hc.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun i => setLIntegral_le_lintegral _ _)
  calc
    _ = ∫⁻ y in ⋃ n, compactCovering P.M n, f y
        ∂riemannianVolumeMeasure I P.M P.metric := by
      rw [iUnion_compactCovering, setLIntegral_univ]
    _ = ⨆ n, ∫⁻ y in compactCovering P.M n, f y
        ∂riemannianVolumeMeasure I P.M P.metric :=
      setLIntegral_iUnion_of_directed f (fun m n => ⟨max m n,
        compactCovering_subset P.M (le_max_left _ _),
        compactCovering_subset P.M (le_max_right _ _)⟩)
    _ ≤ _ := iSup_le fun n => hlocal _ (isCompact_compactCovering P.M n)

end DifferentialGeometry.CheegerGromovCompactness
