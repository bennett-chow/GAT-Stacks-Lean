/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityGoodTime
import RicciFlow.Bamler.Structure.EntropyRigidityUnitBand
import RicciFlow.Bamler.Entropy.KernelWeightedMeasure

/-! # Almost maximal Nash entropy from the original strong splitting data

The entropy conclusion in the unit-radius proof of `Prop_eps_regularity_np2`,
arXiv:2009.03243v2, now follows from its original strong-splitting, selfsimilar
and static inputs. The actual original kernel and Nash reference time are retained.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
  RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

universe u v w

/-- A positive threshold depending only on dimension, the original Nash lower
bound and the requested accuracy forces almost maximal original Nash entropy.
The good slice, its probability and all analytic rigidity inputs are derived. -/
theorem exists_pos_strongSplitting_nash_lower_bound (n : ℕ) (hn : 0 < n)
    (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless], Module.finrank ℝ E = n →
      ∀ (J : RealTimeInterval) (S : SolutionOn (I := I) (M := M) J)
      (K : KernelFunction M) (a b T δ : ℝ) (p : M)
      (y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ),
      IsStrongSplittingMap S.base.metric K T δ 1 p y →
      IsAlmostSelfsimilar S K T δ 1 p → IsAlmostStatic S K T δ 1 p →
      IsSolutionOn S → IsEvolvingHeatKernel S.base.metric a b K →
      MetricFamilyLocallySmoothOn S.base.metric a b →
      a ≤ splittingStart T δ 1 → T ≤ b → Ioo a T ⊆ J.regular → δ ≤ σ →
      -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p →
      -ε ≤ pointedNashEntropy S.base.metric K (T - 1) T p := by
  let A := entropyRigidityInputBound n Y
  obtain ⟨d, hd, hEntropy⟩ := exists_pos_entropyRigidity_on_unit_band.{u,v,w} n A hε
  let σ := entropyRigidityGoodTimeThreshold n Y d
  have hσ : 0 < σ := (entropyRigidityGoodTimeThreshold_spec n Y hd).1
  refine ⟨σ, hσ, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hdim J S K a b T δ p y hy hss hst hS hK hg ha hTb
    hflow hsmall hanchor
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact hn.ne'⟩
  have hsmall' : δ ≤ entropyRigidityGoodTimeThreshold (Module.finrank ℝ E) Y d := by
    simpa only [hdim] using hsmall
  obtain ⟨_, τ, hτ, herr, hA, hmom, hlo⟩ := hy.exists_entropy_rigidity_input_time
    hss hst hS hK hg ha hTb hflow hd hsmall' hanchor
  have hδcap : δ ≤ 1 / 8 :=
    ((entropyRigidityGoodTimeThreshold_spec (Module.finrank ℝ E) Y hd).2.2
      δ hss.epsilon_pos.le hsmall').1
  have hinv : (8 : ℝ) ≤ δ⁻¹ := by
    have hh := inv_anti₀ hss.epsilon_pos hδcap
    norm_num at hh
    exact hh
  have ht : T - τ ∈ Icc (splittingStart T δ 1) (splittingEnd T δ 1) := by
    dsimp [splittingStart, splittingEnd]
    constructor <;> nlinarith only [hτ.1, hτ.2, hinv, hδcap]
  have htT : T - τ < T := sub_lt_self _ (zero_lt_one.trans_le hτ.1)
  have has : a ≤ T - τ := ha.trans ht.1
  have hmeasure : conjugateKernelMeasure S.base.metric K T p (T - τ) =
      perelmanWeightedMeasure (riemannianVolumeMeasure I M (S.base.metric (T - τ)))
        (Module.finrank ℝ E) τ (kernelPotential S.base.metric K (T - τ) T p) := by
    simpa only [sub_sub_cancel] using
      conjugateKernelMeasure_eq_perelmanWeightedMeasure hK has htT hTb p
  have hp : IsProbabilityMeasure (perelmanWeightedMeasure
      (riemannianVolumeMeasure I M (S.base.metric (T - τ))) (Module.finrank ℝ E) τ
      (kernelPotential S.base.metric K (T - τ) T p)) := by
    rw [← hmeasure]
    exact hK.isProbabilityMeasure_conjugate has htT.le hTb p
  rw [hmeasure] at herr hA hmom
  have hloA : ∀ x, -A ≤ kernelPotential S.base.metric K (T - τ) T p x := by
    simpa only [A, hdim] using hlo
  have henergy : (∫ x, DifferentialGeometry.Geometry.Operator.normGradSqFun
      (S.base.metric (T - τ)) (kernelPotential S.base.metric K (T - τ) T p) x
      ∂perelmanWeightedMeasure (riemannianVolumeMeasure I M (S.base.metric (T - τ)))
        (Module.finrank ℝ E) τ (kernelPotential S.base.metric K (T - τ) T p)) ≤ A := by
    simpa only [A, hdim] using hA
  apply hEntropy E H M I hdim (S.base.metric (T - τ))
    (kernelPotential S.base.metric K (T - τ) T p) (kernelPotential_contMDiff hK has htT hTb p)
    (fun i => y i (T - τ)) (fun i => splitting_component_contMDiff (hy.smooth i) ht)
    τ hτ (pointedNashEntropy S.base.metric K (T - 1) T p) hp hloA
  · simpa only [A, hdim] using hmom
  · exact henergy
  · exact herr

end RicciFlow.Bamler.Structure
