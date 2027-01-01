/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitBasicCoveringProof
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport
import RicciFlow.Bamler.Volume.IntervalTransportCovering

/-! # Bamler I, Theorem 9.11, on the rows of a `SmoothSeq`

`RowBasicCoveringStatement` (`NoncollapsedRFLimitBasicCoveringProof.lean`) is Bamler I,
arXiv:2008.07093, `HK08-arxiv-3.tex`, Theorem 9.11 (`Thm_covering`, l.1951–1957), on the rows of a
`SmoothSeq`, with a constant independent of the row.

The kernel-checked interval covering theorem `exists_transportBallOn_cover_rpow`
(`Volume/IntervalTransportCovering.lean`) proves it for the interval transport neighbourhoods
`transportNeighborhoodOn` of an actual Ricci flow on an order-connected time set, with the constant
`transportCoveringConstant n A T⁻ T⁺ λ₀`. This file transfers it to the `P*` neighbourhoods of the
row metric flows `metricFlowOfRicciFlowOn`:

* `wassersteinOnePrimal_kernelProbability_eq_on` — the metric-flow rows are the interval conjugate
  kernel probabilities, and the primal `W₁` is the Riemannian one at the base time;
* `mem_parabolicNeighborhood_iff_mem_transportNeighborhoodOn` — `P*` membership in the metric
  flow is interval transport membership (the `W₁` is finite on the compact slice);
* `rowBasicCovering` — `RowBasicCoveringStatement`, with `C = transportCoveringConstant`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume
open scoped Manifold ContDiff ENNReal NNReal
universe u

namespace RicciFlow.Bamler.Structure

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The metric-flow rows of `metricFlowOfRicciFlowOn` are the interval conjugate kernel
probabilities, and their primal `W₁` is the Riemannian `W₁` of the base-time metric. -/
theorem wassersteinOnePrimal_kernelProbability_eq_on
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) (s t v : J) (hst : s ≤ t) (hsv : s ≤ v) (p q : M) :
    wassersteinOnePrimal
        ((metricFlowOfRicciFlowOn hJ hflow hK).kernelProbability s t hst p)
        ((metricFlowOfRicciFlowOn hJ hflow hK).kernelProbability s v hsv q) =
      riemannianWassersteinOne (g s)
        (conjugateKernelProbabilityOn g K hK hJ s.2 t.2 hst p)
        (conjugateKernelProbabilityOn g K hK hJ s.2 v.2 hsv q) := by
  have heq (w : J) (hsw : s ≤ w) (x : M) :
      (metricFlowOfRicciFlowOn hJ hflow hK).kernelProbability s w hsw x =
        conjugateKernelProbabilityOn g K hK hJ s.2 w.2 hsw x := by
    apply Subtype.ext
    exact metricFlowOfRicciFlowOn_kernel hJ hflow hK hsw x
  rw [wassersteinOnePrimal_eq_wassersteinOne, heq t hst, heq v hsv]
  rfl

/-- **`P*` membership in the Ricci metric flow is interval transport membership.** -/
theorem mem_parabolicNeighborhood_iff_mem_transportNeighborhoodOn
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (x y : (metricFlowOfRicciFlowOn hJ hflow hK).SpaceTime) (A Tm Tp : ℝ≥0)
    (hb : (x.time : ℝ) - Tm ∈ J) :
    y ∈ (metricFlowOfRicciFlowOn hJ hflow hK).parabolicNeighborhood x A Tm Tp hb ↔
      (((show M from y.point), y.time) : M × J) ∈
        transportNeighborhoodOn g K hK hJ ((show M from x.point), x.time) A Tm Tp := by
  let s : J := ⟨(x.time : ℝ) - Tm, hb⟩
  have hsx : s ≤ x.time := show (x.time : ℝ) - Tm ≤ x.time from sub_le_self _ Tm.coe_nonneg
  constructor
  · rintro ⟨hy, hup, hc⟩
    have heq := wassersteinOnePrimal_kernelProbability_eq_on hJ hflow hK s x.time y.time hsx hy
      (show M from x.point) (show M from y.point)
    have hne := riemannianWassersteinOne_ne_top (g s)
      (conjugateKernelProbabilityOn g K hK hJ s.2 x.time.2 hsx x.point)
      (conjugateKernelProbabilityOn g K hK hJ s.2 y.time.2 hy y.point)
    refine ⟨hb, hsx, hy, hup, ?_⟩
    have hc' := (ENNReal.toReal_lt_toReal hne ENNReal.coe_ne_top).2 (lt_of_eq_of_lt heq.symm hc)
    rw [ENNReal.coe_toReal] at hc'
    exact hc'
  · rintro ⟨_, _, hy, hup, hd⟩
    have heq := wassersteinOnePrimal_kernelProbability_eq_on hJ hflow hK s x.time y.time hsx hy
      (show M from x.point) (show M from y.point)
    have hne := riemannianWassersteinOne_ne_top (g s)
      (conjugateKernelProbabilityOn g K hK hJ s.2 x.time.2 hsx x.point)
      (conjugateKernelProbabilityOn g K hK hJ s.2 y.time.2 hy y.point)
    refine ⟨hy, hup, lt_of_eq_of_lt heq ?_⟩
    refine (ENNReal.toReal_lt_toReal hne ENNReal.coe_ne_top).1 ?_
    rw [ENNReal.coe_toReal]
    exact hd

end Bridge

/-! ## The row covering -/

private instance instNeZeroFinrankEuclidean {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- **Bamler I, Theorem 9.11, on the rows** (`RowBasicCoveringStatement`), with the constant
`C = transportCoveringConstant n A T⁻ T⁺ λ₀` of the interval covering theorem. -/
theorem rowBasicCovering : RowBasicCoveringStatement := by
  intro n _ A Tm Tp lam₀ hlam₀
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  refine ⟨transportCoveringConstant n A Tm Tp lam₀,
    (zero_lt_one.trans (one_lt_transportCoveringConstant n A Tm Tp
      (show (0 : ℝ) < lam₀ from hlam₀) (by positivity))).le, ?_⟩
  intro S i x r hr hmargin hb X hX lam hlam hlamle
  let F := S.rowFlow i
  let hJ := limitTimes_ordConnected (S.T i)
  let φ : F.SpaceTime → S.M i × limitTimes (S.T i) := fun y => ((show S.M i from y.point), y.time)
  let ψ : S.M i × limitTimes (S.T i) → F.SpaceTime := fun p => ⟨p.2, p.1⟩
  have hψφ : ∀ y, ψ (φ y) = y := fun _ => rfl
  have hφψ : ∀ p, φ (ψ p) = p := fun _ => rfl
  let X' : Set (S.M i × limitTimes (S.T i)) := ψ ⁻¹' X
  have hX' : X' ⊆ transportNeighborhoodOn (S.g i) (S.K i) (S.isKernel i) hJ (φ x)
      ((A : ℝ) * r) ((Tm : ℝ) * (r : ℝ) ^ 2) ((Tp : ℝ) * (r : ℝ) ^ 2) := by
    intro p hp
    have h := (mem_parabolicNeighborhood_iff_mem_transportNeighborhoodOn hJ (S.isRicciFlowOn i)
      (S.isKernel i) x (ψ p) _ _ _ hb).1 (hX hp)
    push_cast at h
    exact h
  have hpast : (φ x).2.1 - ((Tm : ℝ) + (lam₀ : ℝ) ^ 2) * (r : ℝ) ^ 2 ∈ limitTimes (S.T i) := by
    have h := hmargin
    push_cast at h
    exact h
  obtain ⟨F', hF'X, hcard, hcov⟩ := exists_transportBallOn_cover_rpow hJ (S.isRicciFlowOn i)
    (S.isKernel i) (φ x) (show (0 : ℝ) < r from hr) A.coe_nonneg Tm.coe_nonneg Tp.coe_nonneg
    (show (0 : ℝ) < lam₀ from hlam₀) hpast (show (0 : ℝ) < lam from hlam)
    (show (lam : ℝ) ≤ lam₀ from hlamle) (by rw [hfin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
    X' hX'
  rw [hfin] at hcard
  classical
  refine ⟨F'.image ψ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hF'X (Finset.mem_coe.2 hp)
  · exact (Nat.cast_le.2 Finset.card_image_le).trans hcard
  · intro z hz
    have hz' : φ z ∈ X' := by
      change ψ (φ z) ∈ X
      rw [hψφ]
      exact hz
    obtain ⟨p, hpF, hpz⟩ := mem_iUnion₂.1 (hcov hz')
    obtain ⟨hs, _, _, _, _⟩ := id hpz
    have hy : ((ψ p).time : ℝ) - ((lam * r) ^ 2 : ℝ≥0) ∈ limitTimes (S.T i) := by
      push_cast
      exact hs
    refine ⟨ψ p, Finset.mem_image_of_mem ψ hpF, hy, ?_⟩
    rw [mem_parabolicNeighborhood_iff_mem_transportNeighborhoodOn hJ (S.isRicciFlowOn i)
      (S.isKernel i) (ψ p) z _ _ _ hy]
    change φ z ∈ transportNeighborhoodOn (S.g i) (S.K i) (S.isKernel i) hJ (φ (ψ p)) _ _ _
    rw [hφψ]
    have hc1 : (((lam * r : ℝ≥0)) : ℝ) = (lam : ℝ) * r := by push_cast; ring
    have hc2 : (((lam * r) ^ 2 : ℝ≥0) : ℝ) = ((lam : ℝ) * r) ^ 2 := by push_cast; ring
    rw [hc1, hc2]
    exact hpz

end RicciFlow.Bamler.Structure
