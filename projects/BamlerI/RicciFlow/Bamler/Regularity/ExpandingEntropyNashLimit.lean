/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.ExpandingEntropyFlowLimit
import RicciFlow.Bamler.Regularity.ExpandingEntropyGaussianLimit
import RicciFlow.Bamler.Regularity.PointedEntropyLiminf

/-!
# Original Nash entropy limits from expanding source cylinders

Actual source geometry constructs a complete flow limit, one stationary
Euclidean model and one Gaussian kernel subsequence. Lower semicontinuity
then gives original-reference entropy convergence on that same subsequence
at every fixed positive scale below a given finite horizon. This is pointwise
in the scale, not a uniform small-scale convergence assertion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Flow RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- One subsequence of the ORIGINAL sources has Nash entropy tending to zero
at every fixed scale in `(0,T)`. Actual geometry produces every limit and
analytic input. The original kernels and entropy reference times are retained;
no geometric limit, Gaussian, entropy convergence or small-time uniformity
is supplied as a hypothesis. The subsequence may depend on the finite horizon. -/
theorem exists_subsequence_nashEntropy_tendsto_zero_of_expanding_entropy
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, IsRicciFlowOn (g i) (J i))
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ}
    (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    (hRm : ∀ᶠ i in atTop, ∀ t ∈ Icc (-(R i ^ 2)) 0,
      ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
        curvDerivNorm 0 (g i t) y ≤ (R i)⁻¹ ^ 2)
    (T : ℝ) (hT : 0 < T) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧ ∀ tau ∈ Ioo 0 T,
      Tendsto (fun i => pointedNashEntropy (g (nu i)) (K (nu i))
        (-tau) 0 (X.obj (nu i)).basepoint) atTop (𝓝 0) := by
  obtain ⟨N, _, hadmitted, L, _⟩ :=
    exists_closed_flat_limit_of_expanding_entropy g J hflow hterminal K hK
      hR hRinf hwindow hN hRm T hT
  let XN := X.subseq (fun i => i + N)
  let : ∀ i, CompactSpace (XN.obj i).M := fun i =>
    inferInstanceAs (CompactSpace (X.obj (i + N)).M)
  let : ∀ i, ConnectedSpace (XN.obj i).M := fun i =>
    inferInstanceAs (ConnectedSpace (X.obj (i + N)).M)
  have hshift : StrictMono (fun i : ℕ => i + N) :=
    fun _ _ hij => Nat.add_lt_add_right hij N
  have hfixed (i : ℕ) : Icc (-T) 0 ⊆ J (i + N) := by
    intro t ht
    exact hadmitted i ⟨by linarith [ht.1], ht.2⟩
  have hwindowN := hshift.tendsto_atTop.eventually hwindow
  have hNN := hshift.tendsto_atTop.eventually hN
  have hRmN := hshift.tendsto_atTop.eventually hRm
  have hRinfN := hRinf.comp hshift.tendsto_atTop
  obtain ⟨e, _, hemetric, phi, hphi, _, hcompact⟩ :=
    exists_gaussian_kernel_limit_of_expanding_entropy (X := XN) L
      (fun i => J (i + N)) (fun i => hflow (i + N)) (fun i => hterminal (i + N))
      hfixed (fun i => K (i + N)) (fun i => hK (i + N))
      (fun i => hR (i + N)) hRinfN hwindowN hNN hRmN
  refine ⟨fun i => L.subseq (phi i) + N, hshift.comp (L.strictMono.comp hphi), ?_⟩
  intro tau htau
  apply L.tendsto_pointedNashEntropy_zero_of_gaussian_limit
    (fun i => J (i + N)) (fun i => hflow (i + N))
    (fun i => K (i + N)) (fun i => hK (i + N)) hRinfN hwindowN hNN hphi
    ⟨htau.1, htau.2.le⟩ e (hemetric (-tau) ⟨by linarith [htau.2], by linarith [htau.1]⟩)
  intro x
  exact (hcompact {(tau, x)} (singleton_subset_iff.mpr ⟨htau, mem_univ x⟩)
    isCompact_singleton).tendsto_at (mem_singleton (tau, x))

end RicciFlow.Bamler.Regularity
