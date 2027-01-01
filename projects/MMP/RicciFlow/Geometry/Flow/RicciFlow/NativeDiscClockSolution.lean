/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
import RicciFlow.Analysis.Complex.CanonicalPotentialGeometricRicci
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockEndpoint

/-! # The Ricci solution on the original positive open interval -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- The same fixed volume determines both the speed and
the affine gauge. Only interior smoothness is used. -/
def nativeDiscClockSolutionContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (g : ℝ → SmoothRiemannianMetric II M) (A χ : Form E M 2) (R : M → ℝ)
    (hR : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R y)))
    (f v : ℝ → C^∞⟮II, M; ℝ⟯) (T τ : ℝ) (ht : τ ∈ Ioo 0 T),
    CanonicalKahlerPotential.IsKahler h → (∀ x, 0 < R x) →
    (∀ (x : M) (u w : TangentSpace II x),
      χ x ![u, w] = -2 * (ricciFormAt h x u w -
        manifoldDdc J (fun y => Real.log (R y)) hR x ![u, w])) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace II x →L[ℝ] TangentSpace II x →L[ℝ] ℝ)))
      (Ioo 0 T ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (Ioo 0 T ×ˢ univ) →
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => f r x) (v t x) t) →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
      canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff ∧
      ∀ x, v t x = 2 * Real.log (riemannianVolumeDensity h (g t) x / R x)) →
    let I := RealTimeInterval.openInterval 0 T τ ht
    IsSolutionOn ({ base := { metric := g } } : SolutionOn (I := II) (M := M) I)

omit [FiniteDimensional ℂ E] [SigmaCompactSpace M] [T2Space M] in
private lemma clock_metric_pair (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) :
    MetricOfForm g (canonicalFundamentalForm g) := by
  intro x u w
  rw [canonicalFundamentalForm_apply _ hg.1, hg.1]

private lemma clock_gauge_ricci (h g : SmoothRiemannianMetric II M)
    (χ : Form E M 2) (R : M → ℝ) (hR : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R y)))
    (v : C^∞⟮II, M; ℝ⟯) (hh : CanonicalKahlerPotential.IsKahler h)
    (hp : ∀ x, 0 < R x)
    (hχ : ∀ (x : M) (u w : TangentSpace II x),
      χ x ![u, w] = -2 * (ricciFormAt h x u w -
        manifoldDdc J (fun y => Real.log (R y)) hR x ![u, w]))
    (hg : CanonicalKahlerPotential.IsKahler g)
    (he : ∀ x, v x = 2 * Real.log (riemannianVolumeDensity h g x / R x))
    (x : M) (u w : TangentSpace II x) :
    (χ + manifoldDdc J v v.contMDiff) x ![u, J x w] = -2 * ricciTensor g x u w := by
  have hm := clock_metric_pair g hg
  have hmh := clock_metric_pair h hh
  have hr : ∀ y, v y = 2 * Real.log (FCapacityCanonicalApproximation.volumeRatio
      (canonicalFundamentalForm g) (canonicalFundamentalForm h) y / R y) := by
    intro y
    rw [he, metricDensityRatioPOUContract E M h g y,
      metricDensityRatio_eq_volumeRatio g h _ _ hm hmh y]
  have H := gauge_form_eq _ χ _ h g R hR v v.contMDiff hmh hh.2 hp hχ hg.2 hr hm x u (J x w)
  have hJ : ricciFormAt g x u (J x w) = ricciTensor g x u w :=
    CanonicalKahlerRicciCompatibility.ricciTensor_canonicalJ g hg.1 hg.2 x u w
  exact H.trans (congrArg (fun z : ℝ => -2 * z) hJ)

/-- Differentiate both spatial slots on a closed interior
slab about t. The affine reference exactly cancels the
fixed part of the volume Ricci form in the time derivative. -/
theorem native_disc_clock_solution (h : SmoothRiemannianMetric II M) :
    nativeDiscClockSolutionContract h := by
  intro g A χ R hR f v T τ ht hh hp hχ hj hf hd hg I
  apply isSolutionOn_of_joint_metric I isOpen_Ioo.uniqueDiffOn g hj
  intro t h₁ x u w
  change t ∈ Ioo 0 T at h₁
  obtain ⟨a, ha, hat⟩ := exists_between h₁.1
  obtain ⟨b, htb, hb⟩ := exists_between h₁.2
  have hsub : Icc a b ⊆ Ioo 0 T := Icc_subset_Ioo ha hb
  have hd' := FCapacityPotentialTimeEvolution.manifoldDdcTimeDerivative E M
    (fun s => f s) (fun s => (f s).contMDiff) (v t) (v t).contMDiff a b t
    (hat.trans htb) ⟨hat.le, htb.le⟩ (hf.mono (prod_mono_left hsub))
    (fun y => (hd t h₁ y).hasDerivWithinAt) x u (J x w)
  let Q := fun β : Form E M 2 => β x ![u, J x w]
  have hA : HasDerivAt (fun s => Q A + s * Q χ) (Q χ) t := by
    simpa using (((hasDerivAt_id' t).mul_const (Q χ)).const_add (Q A))
  have he := clock_gauge_ricci h (g t) χ R hR (v t) hh hp hχ (hg t h₁).1 (hg t h₁).2.2 x u w
  rw [← he]
  apply HasDerivAt.hasDerivWithinAt
  apply (hA.add (hd'.hasDerivAt (Icc_mem_nhds hat htb))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h₁] with s hs
  have hω := hg s hs
  change (g s).inner x u w = (A + s • χ + manifoldDdc J (f s) (f s).contMDiff) x ![u, J x w]
  rw [← hω.2.1]
  exact clock_metric_pair (g s) hω.1 x u w

end DifferentialGeometry.PDE.RicciFlow
end
