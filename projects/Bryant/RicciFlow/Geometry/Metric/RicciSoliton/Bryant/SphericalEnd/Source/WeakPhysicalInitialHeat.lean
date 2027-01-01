/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ClosedHeat
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Earlier-time continuity of the original closed-source probabilities

On a compact physical source, the fundamental solution applied to a
nonnegative smooth test approaches its initial value uniformly in space.
Kernel reproduction therefore gives weak convergence of the earlier
transition probabilities at the initial face as well as at interior faces.
-/

open Set MeasureTheory Bamler Filter TopologicalSpace ProbabilityTheory
open scoped ContDiff Manifold Topology
noncomputable section
namespace BryantBlueprint
universe u

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

/-- Chapman--Kolmogorov for a continuous compact-source test in the given
physical coordinates. -/
theorem ClosedFlowSource.integral_evolution_transitionProbabilityIn (S : ClosedFlowSource.{u})
    (a s t : Ico 0 S.endTime) (has : a ≤ s) (hst : s ≤ t) (x : S.Space)
    (φ : S.Space → ℝ) (hφ : Continuous φ)
    (hu : Continuous (kernelEvolutionIn S.coords a φ s)) :
    ∫ z, kernelEvolutionIn S.coords a φ s z
        ∂(transitionProbabilityIn S.coords s t hst x : Measure _) =
      ∫ y, φ y ∂(transitionProbabilityIn S.coords a t (has.trans hst) x : Measure _) := by
  rw [integral_transitionProbabilityIn _ _ _ _ _ hu, integral_transitionProbabilityIn _ _ _ _ _ hφ]
  let F := S.flow
  let f := fun y => φ ((S.coords a).symm y)
  have hc : Continuous f := hφ.comp (S.coords a).symm.continuous
  have hcomp : F.kernel a t (has.trans hst) (S.coords t x) =
      F.kernel a s has ∘ₘ F.kernel s t hst (S.coords t x) :=
    congrArg (fun κ => κ (S.coords t x)) (F.kernel_comp a s t has hst).symm
  unfold kernelEvolutionIn
  simp only [dite_eq_left (show (s : ℝ) ∈ _ ∧ (a : ℝ) ≤ s from ⟨s.2,has⟩),
    dite_eq_left (show (t : ℝ) ∈ _ ∧ (s : ℝ) ≤ t from ⟨t.2,hst⟩),
    dite_eq_left (show (t : ℝ) ∈ _ ∧ (a : ℝ) ≤ t from ⟨t.2,has.trans hst⟩),
    Homeomorph.apply_symm_apply]
  change (∫ z, ∫ y, f y ∂F.kernel a s has z ∂F.kernel s t hst (S.coords t x)) =
    ∫ y, f y ∂F.kernel a t (has.trans hst) (S.coords t x)
  rw [hcomp, Measure.integral_kernel_comp]
  let : CompactSpace (F.Slice a) := (S.coords a).surjective.compactSpace (S.coords a).continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Weak convergence in physical coordinates when the measured time tends to
the initial end of a tested interval from its right. -/
theorem ClosedFlowSource.tendsto_transitionProbabilityIn_earlier (S : ClosedFlowSource.{u})
    (a t : Ico 0 S.endTime) (hat : a < t) (x : S.Space)
    (s : ℕ → Ico 0 S.endTime) (hlo : ∀ j, a ≤ s j) (hhi : ∀ j, s j ≤ t)
    (hl : Tendsto (fun j => (s j : ℝ)) atTop (𝓝 (a : ℝ))) :
    Tendsto (fun j => transitionProbabilityIn S.coords (s j) t (hhi j) x) atTop
      (𝓝 (transitionProbabilityIn S.coords a t hat.le x)) := by
  let : MetrizableSpace S.Space := (S.coords t).isEmbedding.metrizableSpace
  apply SphericalEnd.tendsto_probabilityMeasure_of_contMDiff_tests I₄
  intro φ hφ _ hpos
  let w := kernelEvolutionIn S.coords a φ
  have hw := S.presentation.solves a t hat
    (fun _ hr => ⟨a.property.1.trans hr.1, hr.2.trans_lt t.property.2⟩)
    φ hφ (HasCompactSupport.of_compactSpace _) hpos
  have hws (j : ℕ) : Continuous (w (s j)) :=
    hw.1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨hlo j, hhi j⟩, mem_univ z⟩)
  let μ (j : ℕ) := transitionProbabilityIn S.coords (s j) t (hhi j) x
  have hrep (j : ℕ) := S.integral_evolution_transitionProbabilityIn a (s j) t
    (hlo j) (hhi j) x φ hφ.continuous (hws j)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : ∀ᶠ v : ℝ in 𝓝 (a : ℝ), ∀ z : S.Space,
      v ∈ Icc (a : ℝ) t → |w v z - φ z| < ε/2 := by
    have h := (isCompact_univ (X := S.Space)).eventually_forall_of_forall_eventually (x₀ := (a : ℝ))
      (P := fun v z => v ∈ Icc (a : ℝ) t → |w v z - φ z| < ε/2) (fun z _ => by
        have hdiff : ContinuousOn (fun p : ℝ × S.Space => w p.1 p.2 - φ p.2)
            (Icc (a : ℝ) t ×ˢ univ) := hw.1.sub (hφ.continuous.comp continuous_snd).continuousOn
        have hz := hdiff (a,z) ⟨left_mem_Icc.mpr hat.le,mem_univ z⟩
        have hh := hz.eventually (eventually_abs_sub_lt _ (half_pos hε))
        rw [eventually_nhdsWithin_iff] at hh
        simpa [w, kernelEvolutionIn_initial] using hh)
    simpa using h
  filter_upwards [hl.eventually hq] with j hj
  have hfint (f : S.Space → ℝ) (hf : Continuous f) : Integrable f (μ j : Measure S.Space) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hrep j]
  change dist (∫ z, φ z ∂(μ j : Measure S.Space)) (∫ z, w (s j) z ∂(μ j : Measure S.Space)) < ε
  rw [dist_eq_norm, ← integral_sub (hfint φ hφ.continuous) (hfint _ (hws j))]
  have hb := norm_integral_le_of_norm_le_const (μ := (μ j : Measure S.Space))
    (f := fun z => φ z - w (s j) z)
    (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_sub_comm (φ z)] using (hj z ⟨hlo j,hhi j⟩).le)
  exact hb.trans_lt (by simpa using half_lt_self hε)

end BryantBlueprint
