/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import OpenGram

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

omit [SigmaCompactSpace N] in
/-- The same volume is obtained for any choice of the smooth reference
metric. The resulting measure is exactly the unnormalized top power of
the pulled back target form on the regular open. -/
theorem jacobian_volume (Ω : TopologicalSpace.Opens N) (D : TopologicalSpace.Opens Ω)
    [SigmaCompactSpace D] {γ : Form E N 2} (hc : IsClosedReal11 γ)
    (hp : ∀ x : D, PosAt γ x.val.val) :
    let B := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val
      (DifferentialForm.pullback (Subtype.val : Ω → N) contMDiff_subtype_val γ)
    ∃ k : SmoothRiemannianMetric II D,
      (∀ x v w, k.inner x v w = B x ![v, canonicalRealTangentJ x w]) ∧
      ∀ h : SmoothRiemannianMetric II N, CanonicalKahlerPotential.IsKahler h →
        let hD := (h.restrictOpen Ω).restrictOpen D
        (riemannianVolumeMeasure II D hD).withDensity
            (fun x => ENNReal.ofReal (ambientJacobian h γ x.val.val)) =
          ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ) •
            riemannianVolumeMeasure II D k := by
  intro B
  obtain ⟨k, he, hg⟩ := regular_target_metric Ω D hc hp
  refine ⟨k, he, fun h hk => ?_⟩
  intro hD
  let b := Module.finBasis ℝ E
  let η := canonicalFundamentalForm h
  have hv (x : D) : MixedTrace.metricGram hD x b = twistedGram η x.val.val := by
    ext i j
    have hev (v w : TangentSpace II x.val.val) :
        h.inner x.val.val v w = η x.val.val ![v, canonicalRealTangentJ x.val.val w] := by
      rw [canonicalFundamentalForm_apply h hk.1, hk.1]
    exact hev (b i) (b j)
  have hratio (x : D) : riemannianVolumeDensity hD k x = volumeRatio γ η x.val.val := by
    rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio hD k x b, hv, hg]
    rfl
  rw [riemannianVolumeMeasure_eq_withDensity hD k, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [hratio, ambientJacobian, ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end MMPCheck
end
