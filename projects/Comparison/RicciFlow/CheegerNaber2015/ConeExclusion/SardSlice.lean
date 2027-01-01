/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.JointSlice
import DifferentialGeometry.Topology.Manifold.Sard
import Mathlib.MeasureTheory.Group.Prod

/-! Almost every joint slice obeys the projective-plane obstruction. -/

noncomputable section

open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace F] [BorelSpace F]

/-- Global almost-everywhere regular values of a vector-valued map, obtained
by exhausting a sigma-compact smooth manifold in Sard's theorem. -/
theorem ContMDiff.ae_surjective_mfderiv_on_fiber {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∀ᵐ y ∂μ, ∀ x : M, f x = y → Function.Surjective (mfderiv I 𝓘(ℝ, F) f x) := by
  let bad (n : ℕ) := f '' {x | x ∈ compactCovering M n ∧
    ¬ Function.Surjective (mfderiv I 𝓘(ℝ, F) f x)}
  have hnull : μ (⋃ n, bad n) = 0 :=
    measure_iUnion_null fun n => hf.sard_of_isCompact (isCompact_compactCovering M n) μ
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy x hxy
  by_contra hn
  obtain ⟨n, hx⟩ := exists_mem_compactCovering x
  exact hy (mem_iUnion.mpr ⟨n, x, ⟨hx, hn⟩, hxy⟩)

namespace DifferentialGeometry

/-- For almost every horizontal value and height, a compact joint sublevel
in codimension three has a boundary level different from the projective plane. -/
theorem ae_joint_slice_not_homeomorphic_projectivePlane
    {E F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 3) (μ : Measure F) [μ.IsAddHaarMeasure]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) :
    ∀ᵐ p : F × ℝ ∂μ.prod volume, IsCompact {x : M | f x = p.1 ∧ b x ≤ p.2} →
      ¬ Nonempty ({x : M // f x = p.1 ∧ b x = p.2} ≃ₜ
        Projectivization ℝ (EuclideanSpace ℝ (Fin 3))) := by
  have hf' : ∀ᵐ p : F × ℝ ∂μ.prod volume, ∀ x : M, f x = p.1 →
      Function.Surjective (mfderiv I 𝓘(ℝ, F) f x) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).tendsto_ae.eventually
      (hf.ae_surjective_mfderiv_on_fiber μ)
  have hpair := (hf.prodMk_space hb).ae_surjective_mfderiv_on_fiber (μ.prod volume)
  filter_upwards [hf', hpair] with p hr hj hc
  apply not_homeomorphic_projectivePlane_of_compact_joint_sublevel hdim f p.1 hf hr b p.2 hb _ hc
  intro x hfx hbx
  have hfd := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hbd := ((hb x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd : HasMFDerivAt I 𝓘(ℝ, F × ℝ) (fun z => (f z, b z)) x
      ((mfderiv I 𝓘(ℝ, F) f x).prod (mfderiv I 𝓘(ℝ) b x)) :=
    ⟨hfd.1.prodMk hbd.1, hfd.2.prodMk hbd.2⟩
  intro v
  obtain ⟨w, hw⟩ := hj x (Prod.ext hfx hbx) v
  exact ⟨w, (DFunLike.congr_fun hd.mfderiv w).symm.trans hw⟩

end DifferentialGeometry
