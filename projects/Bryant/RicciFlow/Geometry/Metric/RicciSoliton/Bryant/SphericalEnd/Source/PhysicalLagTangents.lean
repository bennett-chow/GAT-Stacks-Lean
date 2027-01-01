/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalHeatCenterFamily
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedMeasuredCylinder

/-! # Supported measured round tangents on the exact physical lag subsequence -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology NNReal ENNReal
universe u
namespace BryantBlueprint
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
  {t : P.times} {p : P.flow.Slice t} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]

/-- An almost-always measured identification with the round flow need not contain
the terminal time. The original source independently selects its supported
representative preserving time zero. Its own native radius atlas recovers the
round identification on the whole strict past, along exactly the given scales. -/
theorem EntropyFlatTangent.exists_supported_round_along (E : EntropyFlatTangent S Q)
    (h : P.IsTangentFlowAlong t p Q l) {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (e₀ : Q.AEIsometry Q₀) (hround : HasRoundThreeCylinderSlices Q₀) :
    ∃ (F : MetricFlow.{u} (Iic (0 : ℝ))) (μ : F.ConjugateHeatFlow),
      let V := ofConjugateHeatFlowSupport μ
      P.IsTangentFlowAlong t p V l ∧ V.flow.IsFutureContinuous ∧
        V.flow.IsHConcentrated (bamlerHn 4) ∧ IsRoundShrinkingCylinder V := by
  obtain ⟨F,μ,e,hz,_,hc,hf,E',_⟩ := E.exists_realized_support_limit
  obtain ⟨B⟩ := E'.toPhysicalTangentSequence.nonempty_physicalSourceSlabs
  obtain ⟨x⟩ := (ofConjugateHeatFlowSupport μ).nonempty_slice ⟨0,mem_Iic.mpr le_rfl⟩
  obtain ⟨D⟩ := B.nonempty_radiusAtlas hc hf x
  exact ⟨F,μ,isTangentFlowAlong_iff.mpr ((isTangentFlowAlong_iff.mp h).of_aeIsometry e hz),
    hf,hc,E'.isRoundShrinkingCylinder_of_radiusAtlas B D hround (e₀.symm.trans e) hf⟩

/-- Every diverging prescribed lag sequence has a supported measured round
subsequence in its actual parabolic dilations once every tangent has a measured
round representative. The subsequence is selected for the original fixed pole. -/
theorem ClosedFlowSource.exists_round_subsequence_of_lags
    {X : Type u} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    (S : ClosedFlowSource.{u}) (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ Function.support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (t : P.times) (p : P.flow.Slice t)
    (hr : ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity t p Q →
      ∃ V, IsRoundShrinkingCylinder V ∧ Nonempty (Q.AEIsometry V))
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    let d₀ := fun n => centerLength (a n)
    let hl₀ : ∀ n, NeZero (d₀ n) := fun n => ⟨NNReal.coe_ne_zero.mp (centerLength_pos (a n)).ne'⟩
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (F : MetricFlow.{u} (Iic (0 : ℝ)))
        (μ : F.ConjugateHeatFlow),
      let V := ofConjugateHeatFlowSupport μ
      @MetricFlowPair.IsTangentFlowAlong _ P t p V (d₀ ∘ σ) (fun n => hl₀ (σ n)) ∧
        V.flow.IsFutureContinuous ∧ V.flow.IsHConcentrated (bamlerHn 4) ∧
          IsRoundShrinkingCylinder V := by
  intro d₀ hl₀
  let := hl₀
  have hz : Tendsto (fun n => (d₀ n : ℝ)) atTop (𝓝 0) := tendsto_centerLength.comp ha
  obtain ⟨σ,hσ,Q,_,_,hq,⟨E⟩⟩ := S.exists_physical_blowdown_subsequence hB hdom he hcut t p d₀ hz
  let : ∀ n, NeZero ((d₀ ∘ σ) n) := fun n => hl₀ (σ n)
  obtain ⟨V,hr,⟨e⟩⟩ := hr Q (hq.isTangentFlowAtInfinity (hz.comp hσ.tendsto_atTop))
  exact ⟨σ,hσ,E.exists_supported_round_along hq e hr.roundSlices⟩

end BryantBlueprint
