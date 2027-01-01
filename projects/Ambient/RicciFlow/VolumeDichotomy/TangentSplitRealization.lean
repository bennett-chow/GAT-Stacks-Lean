/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentFactorRescalings
import RicciFlow.VolumeDichotomy.TangentGaussianConcentration
import RicciFlow.VolumeDichotomy.TangentGaussianSupport
import RicciFlow.VolumeDichotomy.TangentGaussianIdentification
import RicciFlow.VolumeDichotomy.TangentProductRescaling
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import RicciFlow.MeasureTheory.Measure.SupportOpenPositive
import RicciFlow.MeasureTheory.MetricVariance.Concentration

/-! The global metric-flow splitting data needed to retain a Gaussian line in
an actual tangent. These are original-flow identities, with no limit clauses. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- A genuine global Gaussian split realization on the closed ancient domain.
The kernel clause is the exact metric-flow splitting law at original times.
Translation of the real coordinate places the specified pole at real center0. -/
structure AncientGaussianSplit (P : MetricFlow.{u} (Iic (0 : ℝ))) where
  factor : MetricFlow.{u} (Iic (0 : ℝ))
  identify : ∀ t : Iic (0 : ℝ), WithLp 2 (factor.Slice t × ℝ) ≃ᵢ P.Slice t
  kernel : ∀ s t (hst : s ≤ t) (x : factor.Slice t) (z : ℝ),
    (tangentProductProbability (factor.kernelProbability s t hst x)
      (tangentGaussianProbability z (2 * Real.toNNReal ((t : ℝ) - s))) :
        Measure (WithLp 2 (factor.Slice s × ℝ))).map (identify s) =
      P.kernel s t hst (identify t (WithLp.toLp 2 (x,z)))

/-- Actual ambient concentration implies the same factor concentration. -/
theorem AncientGaussianSplit.factor_concentrated
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    {H : ℝ≥0} (hP : P.IsHConcentrated H) : L.factor.IsHConcentrated H :=
  factor_isHConcentrated_of_gaussian_split_realization L.factor P hP
    (fun t => L.identify t) (fun t => (L.identify t).isometry) L.kernel

/-- The actual based support pair used before rescaling. -/
def AncientGaussianSplit.basedFactor
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩) : MetricFlowPair.{u} (Iic (0 : ℝ)) :=
  tangentBasedFactorPair L.factor isGreatest_Iic z

/-- Original pole specified by the global split realization. -/
def AncientGaussianSplit.pole
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (z : L.factor.Slice ⟨0, by simp⟩) : P.Slice ⟨0, by simp⟩ :=
  L.identify ⟨0, by simp⟩ (WithLp.toLp 2 (z,0))

/-- A full-support singleton terminal slice yields V=0 and b=1 bounds directly. -/
theorem tangent_compactnessBounds_of_singleton_terminal
    {I : Set ℝ} (R : MetricFlowPair.{u} I) (hT : IsGreatest I 0)
    (hp : R.HasSingletonSlice 0) {H : ℝ≥0} (hH : R.flow.IsHConcentrated H) :
    R.CompactnessBounds {0} H 0 (fun _ => 1) 1 := by
  refine ⟨fun t ht => mem_singleton_iff.mp ht ▸ hp.1, hH, ?_, ?_⟩
  · intro hret
    have hsup := hT.csSup_eq
    let t : R.times := ⟨sSup I, by simpa only [hsup] using hp.1⟩
    let μ := R.conjugate.probability t
    let _ : Subsingleton (R.flow.Slice t) := by
      have he : t = (⟨0, hp.1⟩ : R.times) := Subtype.ext hsup
      exact he.symm ▸ hp.2
    obtain ⟨x, _⟩ := Measure.nonempty_support
      (MeasureTheory.IsProbabilityMeasure.ne_zero (μ : Measure (R.flow.Slice t)))
    have hm : (μ : Measure (R.flow.Slice t)) = Measure.dirac x := by
      apply (metricVariance_dirac_eq_zero_iff _ x).mp
      have hed (y : R.flow.Slice t) : edist x y = 0 := by
        rw [Subsingleton.elim x y, edist_self]
      simp only [metricVariance_dirac_left, hed, zero_pow (by decide : 2 ≠ 0), lintegral_zero]
    have he : μ = diracProba x := ProbabilityMeasure.toMeasure_injective hm
    change Compactness.HasVarianceMassBounds μ 1 0 (fun _ => 1)
    rw [he]
    exact Compactness.hasVarianceMassBounds_diracProba x zero_le_one (fun _ _ => le_rfl) 0
  · intro hn
    exact False.elim (hn (by simp only [hT.csSup_eq, mem_singleton_iff]))

end RicciFlow.VolumeDichotomy
