/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialChangeVolume
import SpatialExactShift

/-! # Exact exponential equation in the original volume units -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open MeasureTheory DifferentialGeometry.Integral.Measure
variable [T2Space G] [CompactSpace G]
private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

open private static_metric from OriginalStaticSchwarzSources

/-- The prescribed metric h need not represent the class θ. Change
the smooth forcing once and return to h in the measure identity. -/
theorem spatial_prescribed_equation [Nontrivial E] [ConnectedSpace G] (h : Met)
    (θ : Form₂) (l : ℝ) (z : Sc) : SpatialPrescribedEquation h θ l z := by
  intro closed pt hl
  have ht : IsReal11 θ := closed.2
  let q := metricOfPositiveReal11Form J θ canonicalRealTangentJ_sq ht pt
  let d := riemannianVolumeDensity h q
  have pd (y) : 0 < d y := riemannianVolumeDensity_pos h q y
  have ld : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (d y)) :=
    fun y => (Real.contDiffAt_log.mpr (pd y).ne').contMDiffAt.comp y
      (riemannianVolumeDensity_contMDiff h q y)
  let f : Sc := ⟨fun y => z y - Real.log (d y),z.contMDiff.sub ld⟩
  obtain ⟨u,po,law⟩ := spatial_exact_shift θ l f ht pt closed.1 hl
  let Ω := spatialMAForm θ u
  have ho : IsReal11 Ω := isReal11_add ht (isReal11_manifoldDdc u.contMDiff)
  have cl : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω spatialMAForm manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add,closed.1,
      DifferentialForm.exteriorDerivative_sq,zero_add]
  let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho po
  obtain ⟨kg,form⟩ := static_metric Ω ho po cl
  refine ⟨g,u,kg,form,?_⟩
  have eq : riemannianVolumeDensity q g = volumeRatio Ω θ := funext
    (MixedTrace.gram_compatibility E G Ω θ θ ho ht ht po pt).2.1
  have md (a b : Met) : Measurable (fun y => ENNReal.ofReal (riemannianVolumeDensity a b y)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff a b).continuous.measurable
  have qg := spatial_change_volume q g
  have hq := spatial_change_volume h q
  unfold SpatialChangeVolume at qg hq
  rw [qg,hq,← withDensity_mul _ (md h q) (md q g)]
  congr 1
  funext y
  change ENNReal.ofReal (d y) * ENNReal.ofReal (riemannianVolumeDensity q g y) = _
  rw [eq,← ENNReal.ofReal_mul (pd y).le]
  congr 1
  change d y * volumeRatio (spatialMAForm θ u) θ y = _
  rw [law]
  change d y * Real.exp (l * u y + (z y - Real.log (d y))) = _
  rw [← add_sub_assoc,Real.exp_sub,Real.exp_log (pd y)]
  field_simp [(pd y).ne']


end MMPCheck.Projective
end
