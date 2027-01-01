/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import RicciFlow.Analysis.Integration.CompactSpatialSetIntegral

/-!
# Smoothing by a smooth kernel with a compactly supported sample weight

The expectation and all of its pole derivatives are actual integrals. Compactness
controls the spatial jets locally, while the input test remains merely continuous.
This is a regularity theorem for a supplied kernel, not a heat-kernel constructor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff

open MeasureTheory

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] [CompleteSpace V]

/-- A smooth kernel with a compactly supported sample weight smooths every continuous scalar
test under a fixed measure finite on compact sets. No derivatives of the test are required. -/
theorem ContMDiffOn.integral_smul_compact_support {U : Set M} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasureOnCompacts μ] (k : M × N → V)
    (hk : ContMDiffOn (I.prod J) 𝓘(ℝ, V) ∞ k (U ×ˢ univ))
    (φ : N → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => ∫ y, φ y • k (x, y) ∂μ) U := by
  intro p hp
  let W := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) hU
  have hpW : extChartAt I p p ∈ W := by
    refine ⟨mem_extChartAt_target p, ?_⟩
    simpa only [mem_preimage, (extChartAt I p).left_inv (mem_extChartAt_source p)] using hp
  let f : E × N → V := fun z => k ((extChartAt I p).symm z.1, z.2)
  have hf : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, V) ∞ f
      (W ×ˢ univ) := by
    exact hk.comp (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
      (fun _ hz => hz.1.1)).prodMk contMDiffOn_snd)
      (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hs (y : N) : ContDiffOn ℝ ∞ (fun z => f (z, y)) W :=
    (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hz => ⟨hz, mem_univ _⟩)).contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun z => ∫ y, φ y • f (z, y) ∂μ) W := by
    rw [contDiffOn_infty]
    intro n
    have hjet (j : ℕ) (_ : j ≤ n) : ContinuousOn
        (fun z : E × N => iteratedFDeriv ℝ j (fun x => φ z.2 • f (x, z.2)) z.1)
        (W ×ˢ tsupport φ) := by
      have hc := (hφ.comp continuous_snd).continuousOn.smul
        (ContMDiffOn.iteratedFDeriv_fst hW hf j).continuousOn
      apply (hc.mono (Set.prod_mono (Subset.refl W) (subset_univ _))).congr
      intro z hz
      exact (iteratedFDeriv_const_smul_apply' (a := φ z.2) (i := j)
        (((hs z.2).of_le (by simp)).contDiffAt (hW.mem_nhds hz.1)))
    have hh := DifferentialGeometry.Integral.Measure.contDiffOn_setIntegral_and_jets
      (μ := μ) hcφ hW (fun x y => φ y • f (x, y))
      (fun y _ => ((hs y).of_le (by simp)).const_smul (φ y)) hjet
    have he (x : E) : (∫ y in tsupport φ, φ y • f (x, y) ∂μ) =
        ∫ y, φ y • f (x, y) ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])
    simpa only [he] using hh.1
  have hh := (hi.contDiffAt (hW.mem_nhds hpW)).contMDiffAt.comp p
    (contMDiffAt_extChartAt (I := I))
  apply ContMDiffAt.contMDiffWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p] with z hz
  simp only [Function.comp_def, f, (extChartAt I p).left_inv hz]

/-- The global form of smoothing by a smooth kernel with a compactly supported sample weight. -/
theorem ContMDiff.integral_smul_compact_support (μ : Measure N) [IsFiniteMeasureOnCompacts μ]
    (k : M × N → V) (hk : ContMDiff (I.prod J) 𝓘(ℝ, V) ∞ k)
    (φ : N → ℝ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ContMDiff I 𝓘(ℝ, V) ∞ (fun x => ∫ y, φ y • k (x, y) ∂μ) := by
  apply contMDiffOn_univ.mp
  exact ContMDiffOn.integral_smul_compact_support isOpen_univ μ k
    (by simpa only [univ_prod_univ] using hk.contMDiffOn) φ hφ hcφ
