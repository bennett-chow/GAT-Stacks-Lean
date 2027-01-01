/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InnerKernelWeakRows
import RicciFlow.VolumeDichotomy.CompactModelBounds
import RicciFlow.VolumeDichotomy.CanonicalInnerKernelLimit

/-! # The original candidate witness produces its own closed weak rows -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- At a fixed tolerance the original candidate's metric convergence, the
specified minimal kernels and a compact model coordinate yield weak maps on
all late *same* closed rows. No operator, Jacobian, extension or source weak-map
assumption is present. Every finite model bound is derived by compactness.
The true pole is the image of `z` in the recentered comparison chart; both
source offsets are retained literally in the conclusion. -/
theorem scalar_inner_fixed_tolerance_weak_maps
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (hdim : Module.finrank ℝ E = 4)
    (n : ℕ) {q h δ : ℝ} (hq : 0 < q) (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one)
    (z : M) (v : ℝ → M → ℝ) {C : Set M} (hC : IsCompact C)
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (Iio q ×ˢ univ))
    (hsupp : ∀ s ≤ h, Function.support (v s) ⊆ C)
    (hwin : Icc (splittingStart h δ 1) (splittingEnd h δ 1) ⊆ Ioo (-((n : ℝ) + 1)) h)
    {β : ℝ} (hβ : 0 < β)
    (hsmall : 2 * β * (splittingEnd h δ 1 - splittingStart h δ 1) ≤ δ)
    (hmodel : ∀ t ∈ Icc (splittingStart h δ 1) (splittingEnd h δ 1),
      (∫⁻ x, ENNReal.ofReal (|deriv (fun s => v s x) t -
        laplacian (LeviCivita (localSignScaledMetric hn q hq t))
          (localSignScaledMetric hn q hq t) (v t) x| +
            |normGradSqFun (localSignScaledMetric hn q hq t) (v t) x - 1|)
              ∂transportedPoleMeasure hn μ q h z t) ≤ ENNReal.ofReal β) :
    let : CompactSpace N := ⟨W.source.closed⟩
    let d := 2 * scalarSourceDepth n q + 1
    ∀ᶠ j in atTop, IsWeakSplittingMap
      (V.scalarRecanonicalMetric ((W.tail d).offset+j) hq)
      (V.scalarDiagonalKernel ((W.tail d).offset+j) hq hh) h δ 1
      (W.scalarComparisonMap d V j z)
      (fun _ : Fin 1 => transportedScalar (W.scalarComparisonMap d V j) v) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let d := 2 * scalarSourceDepth n q + 1
  let l := -((n : ℝ) + 1)
  let J := Icc (splittingStart h δ 1) (splittingEnd h δ 1)
  let G := localSignScaledMetric hn q hq
  let cmp := W.scalarKernelComparison n hq hh V
  have hqh : h < q := hh.trans_lt (half_lt_self hq)
  have hlh : l < h := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hord := splitting_time_order (T := h) hδ hδ1 zero_lt_one
  have hJd : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hord.1
  have hJS : J ⊆ Iio h := fun _ ht => ht.2.trans_lt hord.2
  have hzero : ∀ t ∈ Iio h, ∀ x, x ∉ C → v t x = 0 := by
    intro t ht x hx
    by_contra hnz
    exact hx (hsupp t ht.le hnz)
  have hvh := hv.mono (Set.prod_mono (Iio_subset_Iio hqh.le) Subset.rfl)
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hG := scalarBlowupMetric_isSolutionOn hn hq D (fun _ ht => ht)
  have hreg : Icc l h ⊆ D.regular := fun _ ht => ht.2.trans_lt hqh
  have hflow := nativeRicciFlowOn_of_solutionOn_regular_subset _ hG hreg
  have hstart : splittingStart h δ 1 ∈ Icc l h :=
    ⟨(hwin ⟨le_rfl,hord.1.le⟩).1.le,hord.1.le.trans hord.2.le⟩
  have hend : splittingEnd h δ 1 ∈ Icc l h :=
    ⟨(hwin ⟨hord.1.le,le_rfl⟩).1.le,hord.2.le⟩
  have hg := (hflow.locallySmooth _ hstart _ hend hord.1.le).contMDiffOn
  obtain ⟨k,hk,hraw⟩ := W.scalar_inner_kernel_uniform hLu μ hprob hmin n hq hh hh₀ V z
  obtain ⟨A,hA,hheat,hgram⟩ := exists_compact_model_weak_error_bound G isCompact_Icc hJd
    hg v isOpen_Iio hJS hvh hC
  obtain ⟨L,P,hL,hP,href,hvol⟩ := exists_compact_reference_volume_bounds cmp.reference G
    hord.1.le hg hC
  have hkcont : ContinuousOn (uncurry k) (J ×ˢ C) := hk.fundamental.smooth.continuousOn.mono
    (Set.prod_mono hwin (subset_univ C))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn hkcont
  have hkb : ∀ t ∈ J, ∀ x ∈ C, |k t x| ≤ max 0 B := by
    intro t ht x hx
    have hh := hB (t,x) ⟨ht,hx⟩
    change ‖k t x‖ ≤ B at hh
    simpa only [Real.norm_eq_abs] using hh.trans (le_max_right 0 B)
  have hraw' (ε : ℝ) (hε : 0 < ε) :=
    (hraw C hC _ _ hwin ε hε).mono (fun _ hj t ht x hx => (hj t ht x hx).le)
  have hK' (j : ℕ) := V.scalarDiagonalKernel_spec ((W.tail d).offset+j) hq hh
    (splittingStart h δ 1) hstart h ⟨hlh.le,le_rfl⟩ (hord.1.le.trans hord.2.le)
  have hmodels : ∀ t ∈ J,
      (∫⁻ x, ENNReal.ofReal (|derivWithin (fun s => v s x) J t -
        laplacian (LeviCivita (G t)) (G t) (v t) x| +
          |normGradSqFun (G t) (v t) x - 1|) ∂transportedPoleMeasure hn μ q h z t) ≤
            ENNReal.ofReal β := by
    intro t ht
    have hder (x : M) : derivWithin (fun s => v s x) J t = deriv (fun s => v s x) t := by
      have htq : t < q := lt_trans (hJS ht) hqh
      have hjoint : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v) (t,x) :=
        hv.contMDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨htq,mem_univ x⟩)
      have hd := hjoint.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
      have hdf : DifferentiableAt ℝ (fun s => v s x) t :=
        hd.contDiffAt.differentiableAt (by simp)
      exact hdf.derivWithin (hJd t ht)
    simp_rw [hder]
    exact hmodel t ht
  exact InnerKernelComparison.eventually_isWeakSplittingMap hdim hδ hδ1 G
    (fun j => V.scalarRecanonicalMetric ((W.tail d).offset+j) hq)
    (W.scalarComparisonMap d V)
    (fun j => V.scalarDiagonalKernel ((W.tail d).offset+j) hq hh) cmp hwin hK' hC z
    (transportedPoleMeasure hn μ q h z) (transportedPoleMeasure_probability hn μ hprob q h z)
    k hk hraw' v isOpen_Iio hJS hvh hzero hg hA hL hP (le_max_left _ _) hβ
    href hvol hkb hheat hgram hmodels hsmall

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
