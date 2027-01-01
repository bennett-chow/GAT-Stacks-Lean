/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ReferenceComap
import ReferenceMetric
import QuadraticVolume

/-! # Domination by a fixed smooth volume on the outgoing resolution -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open ComplexManifold.PotentialCurrent DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

variable (N M : Type) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- The compact ambient form controls the metric on the common open even
when the form degenerates elsewhere. The constant is independent of time. -/
theorem ambient_ceiling : AmbientCeiling (E := E) N M := by
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro Y I J _ _ _ _ w P V _ _ _ _ p r hp hr B A hB hA i hi ι emb lab β k repr θ push D Ω _ _
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  intro b hb compat H hH
  let g := Diffeomorph.pullbackMetricCross (k.restrictOpen D) b
  have test := reference_metric hp hr hB hA i hi k repr D Ω b hb
    (fun x => (lab _).trans (compat x))
  constructor
  · intro x v hv
    exact (g.pos x v hv).trans_eq (test x v)
  obtain ⟨c, hc, _, upper⟩ := CompactMixedSquareBound.exists_compact_real11_domination H hH.1
    A hA.1.2 isCompact_univ (fun x hx => (hx (mem_univ x)).elim)
  have diag (y : M) (v : TangentSpace II y) :
      A y ![v, canonicalRealTangentJ y v] ≤ c * H.inner y v v := by
    have u := upper.2 y v
    rw [form_sub_apply, form_smul_apply, canonicalFundamentalForm_apply H hH.1, hH.1] at u
    exact sub_nonneg.mp u
  have bound (x : Ω) (v : TangentSpace II x) :
      g.inner x v v ≤ c * (H.restrictOpen Ω).inner x v v := by
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    exact (test x v).trans_le (diag x.val v)
  let f : ℝ := (Module.finrank ℂ E).factorial
  have hf : 0 < f := by unfold f; positivity
  refine ⟨f * Real.sqrt (c ^ Module.finrank ℝ E), by positivity, ?_⟩
  rw [← push, reference_comap emb D Ω b k, ENNReal.ofReal_mul hf.le, mul_smul]
  exact _root_.smul_le_smul_left _ (quadratic_volume (H.restrictOpen Ω) g c hc bound)

end MMPCheck.Projective
end
