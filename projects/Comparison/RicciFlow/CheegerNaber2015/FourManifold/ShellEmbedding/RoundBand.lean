/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.RoundParameters
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Compact

/-! The canonical compact radial band, its metric strain, and transport of its embeddings. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone HarmonicRadius
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- A closed radial band of the smooth punctured flat quotient, in its canonical polar model. -/
def roundShell (Q : RoundSphereQuotient V 3) (a b : ℝ) : Set (positiveRadius × Q.Q) :=
  {z | a ≤ z.1.val ∧ z.1.val ≤ b}

theorem isCompact_roundShell (Q : RoundSphereQuotient V 3) {a b : ℝ} (ha : 0 < a) :
    IsCompact (roundShell Q a b) := by
  let := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
  have h : IsCompact ((Subtype.val : positiveRadius → ℝ) ⁻¹' Icc a b) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
    rintro t ht
    exact ⟨⟨t,ha.trans_le ht.1⟩,rfl⟩
  have he : roundShell Q a b =
      (Subtype.val ⁻¹' Icc a b : Set positiveRadius) ×ˢ (univ : Set Q.Q) := by
    ext z
    simp [roundShell]
  rw [he]
  exact h.prod isCompact_univ

theorem roundShell_nonempty (Q : RoundSphereQuotient V 3) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (roundShell Q a b).Nonempty := by
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (E := V) (x := 0)).mpr zero_le_one
  exact ⟨(⟨a,ha⟩, Q.proj ⟨z,hz⟩),le_rfl,hab⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

/-- The bilinear metric error on the punctured quotient is measured using the canonical
smooth cone metric dr² + r²g_round. -/
def IsRoundShellMetricApproximation (Q : RoundSphereQuotient V 3)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (f : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (ε : ℝ) : Prop :=
  let q := smoothConeMetric Q.gQuot
  ∀ z ∈ f.source, ∀ u v : TangentSpace J z,
    |g.inner (f z) (mfderiv J (𝓡 4) f z u) (mfderiv J (𝓡 4) f z v) - q.inner z u v| ≤
      ε * Real.sqrt (q.inner z u u) * Real.sqrt (q.inner z v v)

theorem isRoundShellMetricApproximation_comp {N : Type*} [MetricSpace N] [ChartedSpace V N]
    [IsManifold (𝓡 4) ∞ N] (Q : RoundSphereQuotient V 3) (q : SmoothRiemannianMetric (𝓡 4) N)
    (g : SmoothRiemannianMetric (𝓡 4) M) (A : Diffeomorph J (𝓡 4) (positiveRadius × Q.Q) N ∞)
    (hA : Diffeomorph.pullbackMetricCross q A = smoothConeMetric Q.gQuot)
    (e : PartialDiffeomorph (𝓡 4) (𝓡 4) N M ∞) {ε : ℝ} (he : IsMetricApproximation q g e ε) :
    IsRoundShellMetricApproximation Q g (A.toPartialDiffeomorph.trans e) ε := by
  intro z hz u v
  have hz' : A z ∈ e.source := hz.2
  have hd := mfderiv_comp z (e.mdifferentiableAt (by simp) hz')
    (A.contMDiff.mdifferentiable (by simp) z)
  have h (u v : TangentSpace J z) := congrArg (fun q' : SmoothRiemannianMetric J _ =>
    q'.inner z u v) hA
  change ∀ u v, q.inner (A z) (mfderiv J (𝓡 4) A z u) (mfderiv J (𝓡 4) A z v) = _ at h
  have h' := he (A z) hz' (mfderiv J (𝓡 4) A z u) (mfderiv J (𝓡 4) A z v)
  change |g.inner (e (A z)) (mfderiv J (𝓡 4) (e ∘ A) z u) (mfderiv J (𝓡 4) (e ∘ A) z v) -
    _| ≤ _
  rw [hd]
  simpa only [ContinuousLinearMap.comp_apply,h] using h'

end DifferentialGeometry.FourManifold
