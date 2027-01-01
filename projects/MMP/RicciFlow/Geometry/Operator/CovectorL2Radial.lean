/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorRadialStability

/-! # Continuous aligned radial map on the original physical L2 completion -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
namespace DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_aligned_l2 (g : SmoothRiemannianMetric I M)
    (u : CovectorL2 g) (b : ScalarL2 g)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ physicalNorm g u x) :
    ∃ w : CovectorL2 g, Aligned g (physicalNorm g) u w b := by
  classical
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hb0 : b = 0 := Lp.ext (Eventually.of_forall fun x => isEmptyElim x)
      exact ⟨0, by simp [Aligned, hb0, physicalNorm_zero]⟩
  | inr he =>
      let := he
      obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
      let A := covectorCoordinates g c hc
      obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp (oneL2_dense g u)
      choose α hα using hv
      have hαlim : Tendsto (fun j => oneL2 (baseCore g) (α j)) atTop (𝓝 u) :=
        hvlim.congr' (Eventually.of_forall fun j => (hα j).symm)
      obtain ⟨f, hf, hflim⟩ := mem_closure_iff_seq_limit.mp (scalarH1ToL2_denseRange g b)
      choose β hβ using hf
      have hβlim : Tendsto (fun j => scalarH1ToL2 g (β j)) atTop (𝓝 b) :=
        hflim.congr' (Eventually.of_forall fun j => (hβ j).symm)
      choose w _hw hcoord using fun j => radialTest_realize_tendsto g c hc (α j) (β j)
      have hAu := (A.continuous.tendsto u).comp hαlim
      simp only [Function.comp_def, A, covectorCoordinates_core] at hAu
      have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, A u x = 0 → b x = 0 := by
        filter_upwards [hb, covectorCoordinates_physicalNorm g c hc u] with x hx hn
        change ‖A u x‖ = physicalNorm g u x at hn
        intro hx0
        exact le_antisymm (by simpa only [← hn, hx0, norm_zero] using hx.2) hx.1
      have hr := radialLp_joint_tendsto hAu hβlim hz
      have hclosed : IsClosed (range A) :=
        (covectorCoordinates_isometry g c hc).isClosedEmbedding.isClosed_range
      obtain ⟨z, hzcoord⟩ := hclosed.mem_of_tendsto hr
        (Eventually.of_forall fun j => ⟨w j, hcoord j⟩)
      exact ⟨z, aligned_of_radial_coordinates g c hc u z b hb hzcoord⟩

/-- Every admissible native L2 pair has a unique continuous aligned radial output. -/
theorem exists_unique_continuous_aligned_map (g : SmoothRiemannianMetric I M) :
    let A := {p : CovectorL2 g × ScalarL2 g //
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        0 ≤ p.2 x ∧ p.2 x ≤ physicalNorm g p.1 x}
    ∃! Z : A → CovectorL2 g,
      Continuous Z ∧ ∀ p : A,
        Aligned g (physicalNorm g) p.val.1 (Z p) p.val.2 ∧ ‖Z p‖ = ‖p.val.2‖ := by
  classical
  intro A
  choose Z hZ using fun p : A => exists_aligned_l2 g p.val.1 p.val.2 p.property
  have hc : Continuous Z := by
    apply continuous_iff_seqContinuous.mpr
    intro s p hp
    exact aligned_strong_tendsto g
      (((continuous_fst.comp continuous_subtype_val).tendsto p).comp hp)
      (((continuous_snd.comp continuous_subtype_val).tendsto p).comp hp)
      (fun j => (s j).property) p.property (fun j => hZ (s j)) (hZ p)
  refine ⟨Z, ⟨hc, fun p => ⟨hZ p, ?_⟩⟩, ?_⟩
  · rw [← physicalNorm_norm g (Z p), (hZ p).1]
  · intro W hW
    funext p
    exact aligned_unique g p.val.1 (W p) (Z p) p.val.2 p.property (hW.2 p).1 (hZ p)

end DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
