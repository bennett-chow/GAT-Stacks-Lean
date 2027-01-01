/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ContinuousRepresentative

/-! Actual strong endpoints and the literal original compatible datum. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace V] [CompleteSpace W]

/-- The initial datum is identified by density of the actual embedding. -/
theorem initial_identification (ι : V →L[ℝ] W) (hd : DenseRange ι)
    (T : ℝ) (hT : 0 < T) (u : timeL2 V T)
    (w : timeH1 (V →L[ℝ] ℝ) T) (U : ℝ → W) (f₀ : W)
    (hU : IsTrace V W ι T u w U)
    (hf : w.initial = massEmbedding V W ι f₀) : U 0 = f₀ := by
  apply massEmbedding_injective V W ι hd
  calc
    massEmbedding V W ι (U 0) = w.toFun 0 := hU.2.2.1 0 ⟨le_rfl, hT.le⟩
    _ = w.initial := w.toFun_zero
    _ = massEmbedding V W ι f₀ := hf

omit [InnerProductSpace ℝ W] in
/-- Both endpoint traces are strong norm-topology limits, not weak-* limits. -/
theorem both_strong_traces (T : ℝ) (hT : 0 < T) (U : ℝ → W)
    (hU : ContinuousOn U (Icc (0 : ℝ) T)) :
    Tendsto U (𝓝[Icc (0 : ℝ) T] 0) (𝓝 (U 0)) ∧
    Tendsto U (𝓝[Icc (0 : ℝ) T] T) (𝓝 (U T)) := by
  exact ⟨hU 0 ⟨le_rfl, hT.le⟩, hU T ⟨hT.le, le_rfl⟩⟩

/-- Source candidate proving the full literal original output from the stronger producer.
The stronger producer itself is an explicit unfinished internal obligation. -/
theorem original_of_native (hn : NativeContract V W) : OriginalFamily V W := by
  intro ι hi hd T hT u w f₀ hmass hf₀
  obtain ⟨U, hU⟩ := hn ι hi hd T hT u w hmass
  refine ⟨U, hU.1, hU.2.1, ?_, hU.2.2.2.1⟩
  exact initial_identification V W ι hd T hT u w U f₀ hU hf₀

/-- The literal original type rejects a wrong dual initial value; no trace is patched in. -/
theorem incompatible_datum (ι : V →L[ℝ] W) (hd : DenseRange ι)
    (f₀ f₁ : W) (h : f₀ ≠ f₁) :
    massEmbedding V W ι f₀ ≠ massEmbedding V W ι f₁ := by
  exact fun he => h (massEmbedding_injective V W ι hd he)
end Pro.HilbertTriple
