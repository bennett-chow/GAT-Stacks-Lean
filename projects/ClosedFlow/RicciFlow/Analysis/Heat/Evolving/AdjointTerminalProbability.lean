/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual adjoint evolution of terminal probability densities

The same full kernel propagates terminal data backwards against the actual
terminal Riemannian volume. Its earlier mass equals the terminal mass,
including the identity at equal time. Nonnegativity, strict positivity and
the resulting probability measure are produced from the terminal density.
Smooth data have joint smoothness through both physical endpoint faces.

The generic mass and positivity statements require no Ricci equation,
connectedness, positive dimension or extra geometric regularity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- Continuous terminal data give a continuous earlier spatial density,
including equal time, without an additional metric-family hypothesis. -/
theorem IsEvolvingHeatKernel.continuous_adjointEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {v : M → ℝ} (hv : Continuous v) :
    Continuous (Pseudolocality.adjointEvolution g K t v s) := by
  change Continuous (fun y => Pseudolocality.adjointEvolution g K t v s y)
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simpa only [Pseudolocality.adjointEvolution, ite_true] using hv
  · have hc : Continuous (fun p : M × M => K p.2 t p.1 s * v p.2) :=
      ((hK.smooth.contMDiff_spatial has hlt htb).continuous.comp
        (continuous_snd.prodMk continuous_fst)).mul (hv.comp continuous_snd)
    have hi : Continuous (fun y => ∫ x, K x t y s * v x ∂sliceVolume g t) := by
      rw [← continuousOn_univ]
      exact continuousOn_integral_of_compact_support isCompact_univ hc.continuousOn
        (fun _ y _ hy => (hy (mem_univ y)).elim)
    simpa only [Pseudolocality.adjointEvolution, ite_eq_right hlt.ne] using hi

/-- Actual adjoint evolution is integrable at the earlier Riemannian volume,
including equal time. Signed continuous terminal data are allowed. -/
theorem IsEvolvingHeatKernel.integrable_adjointEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {v : M → ℝ} (hv : Continuous v) :
    Integrable (Pseudolocality.adjointEvolution g K t v s) (sliceVolume g s) := by
  change Integrable (fun y => Pseudolocality.adjointEvolution g K t v s y) (sliceVolume g s)
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simpa only [Pseudolocality.adjointEvolution, ite_true] using
      hv.integrable_of_hasCompactSupport (μ := sliceVolume g s)
        (HasCompactSupport.of_compactSpace v)
  · let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    have hc : Continuous (fun p : M × M => K p.1 t p.2 s * v p.1) :=
      (hK.smooth.contMDiff_spatial has hlt htb).continuous.mul (hv.comp continuous_fst)
    have hi : Integrable (fun p : M × M => K p.1 t p.2 s * v p.1)
        ((sliceVolume g t).prod (sliceVolume g s)) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [Pseudolocality.adjointEvolution, ite_eq_right hlt.ne] using
      hi.integral_prod_right

/-- The earlier mass of the same actual adjoint evolution is the terminal
mass. Fubini is justified by compact product integrability; terminal data
may be signed, and both physical time faces are included. -/
theorem IsEvolvingHeatKernel.integral_adjointEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {v : M → ℝ} (hv : Continuous v) :
    (∫ y, Pseudolocality.adjointEvolution g K t v s y ∂sliceVolume g s) =
      ∫ x, v x ∂sliceVolume g t := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simp only [Pseudolocality.adjointEvolution, ite_true]
  · let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    have hc : Continuous (fun p : M × M => K p.1 t p.2 s * v p.1) :=
      (hK.smooth.contMDiff_spatial has hlt htb).continuous.mul (hv.comp continuous_fst)
    have hi : Integrable (fun p : M × M => K p.1 t p.2 s * v p.1)
        ((sliceVolume g t).prod (sliceVolume g s)) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ y, ∫ x, K x t y s * v x ∂sliceVolume g t ∂sliceVolume g s := by
        simp only [Pseudolocality.adjointEvolution, ite_eq_right hlt.ne]
      _ = ∫ x, ∫ y, K x t y s * v x ∂sliceVolume g s ∂sliceVolume g t :=
        (integral_integral_swap hi).symm
      _ = ∫ x, v x ∂sliceVolume g t := by
        simp only [integral_mul_const, hK.mass s t has hlt htb, one_mul]

/-- Nonnegative terminal data remain nonnegative under the actual adjoint
evolution, including the terminal identity. -/
theorem IsEvolvingHeatKernel.adjointEvolution_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {v : M → ℝ} (hv : ∀ x, 0 ≤ v x) (y : M) :
    0 ≤ Pseudolocality.adjointEvolution g K t v s y := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simpa only [Pseudolocality.adjointEvolution, ite_true] using hv y
  · simp only [Pseudolocality.adjointEvolution, ite_eq_right hlt.ne]
    exact integral_nonneg (fun x => mul_nonneg (hK.positive s t has hlt htb x y).le (hv x))

/-- Strictly positive continuous terminal data remain strictly positive at
every earlier point, without an added connectedness or mass premise. -/
theorem IsEvolvingHeatKernel.adjointEvolution_pos
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {v : M → ℝ} (hv : Continuous v) (hvpos : ∀ x, 0 < v x) (y : M) :
    0 < Pseudolocality.adjointEvolution g K t v s y := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simpa only [Pseudolocality.adjointEvolution, ite_true] using hvpos y
  · let : (sliceVolume g t).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure (g t)
    have hc : Continuous (fun x => K x t y s * v x) :=
      ((hK.smooth.contMDiff_spatial has hlt htb).continuous.comp
        (continuous_id.prodMk continuous_const)).mul hv
    have hp (x : M) : 0 < K x t y s * v x :=
      mul_pos (hK.positive s t has hlt htb x y) (hvpos x)
    simpa only [Pseudolocality.adjointEvolution, ite_eq_right hlt.ne] using
      integral_pos_of_integrable_nonneg_nonzero hc
        (hK.integrableLater s t has hlt htb y v hv) (fun x => (hp x).le) (hp y).ne'

/-- At a strict earlier time, nonnegative continuous terminal data of
positive mass give a strictly positive density, even if the data vanish. -/
theorem IsEvolvingHeatKernel.adjointEvolution_pos_of_integral_pos
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {v : M → ℝ} (hv : Continuous v) (hvnonneg : ∀ x, 0 ≤ v x)
    (hvmass : 0 < ∫ x, v x ∂sliceVolume g t) (y : M) :
    0 < Pseudolocality.adjointEvolution g K t v s y := by
  have hex : ∃ x, 0 < v x := by
    by_contra! h
    exact (not_lt_of_ge (integral_nonpos h)) hvmass
  obtain ⟨z, hz⟩ := hex
  let : (sliceVolume g t).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (g t)
  have hc : Continuous (fun x => K x t y s * v x) :=
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_id.prodMk continuous_const)).mul hv
  have hp (x : M) : 0 ≤ K x t y s * v x :=
    mul_nonneg (hK.positive s t has hst htb x y).le (hvnonneg x)
  simpa only [Pseudolocality.adjointEvolution, ite_eq_right hst.ne] using
    integral_pos_of_integrable_nonneg_nonzero hc
      (hK.integrableLater s t has hst htb y v hv) hp
      (mul_pos (hK.positive s t has hst htb z y) hz).ne'

/-- A continuous nonnegative terminal probability density gives an actual
probability measure at every earlier time, with the correct moving volume. -/
theorem IsEvolvingHeatKernel.isProbabilityMeasure_adjointEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {v : M → ℝ} (hv : Continuous v) (hvnonneg : ∀ x, 0 ≤ v x)
    (hvmass : (∫ x, v x ∂sliceVolume g t) = 1) :
    IsProbabilityMeasure ((sliceVolume g s).withDensity
      (fun y => ENNReal.ofReal (Pseudolocality.adjointEvolution g K t v s y))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hK.integrable_adjointEvolution has hst htb hv)
      (Eventually.of_forall (hK.adjointEvolution_nonneg has hst htb hvnonneg)),
    hK.integral_adjointEvolution has hst htb hv, hvmass, ENNReal.ofReal_one]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

/-- Smooth terminal data give actual joint smoothness through both original
physical endpoints. The supplied full kernel produces the adjoint law;
callers need only the locally smooth metric family and terminal datum. -/
theorem IsEvolvingHeatKernel.contMDiffOn_adjointEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ht : t ∈ Ioc a b)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (Pseudolocality.adjointEvolution g K t v)) (Icc a t ×ˢ univ) :=
  ((Pseudolocality.analyticOutputs_of_full_kernel hK
    (ht.1.trans_le ht.2) hg).adjointData t ht v hv.continuous).2.2.2.2 hv

/-- Closed joint smoothness after an arbitrary affine reversal of time.
The reference `T` is not required to be a physical flow time. -/
theorem IsEvolvingHeatKernel.contMDiffOn_adjointEvolution_reverse
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T δ L : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (ht : t ∈ Ioc a b)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (ha : a ≤ T - L) (hterminal : T - δ ≤ t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Pseudolocality.adjointEvolution g K t v (T - p.1) p.2)
      (Icc δ L ×ˢ univ) := by
  apply (hK.contMDiffOn_adjointEvolution hg ht hv).comp
    ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
  intro p hp
  exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩

end RicciFlow.Analysis.Heat.Evolving
