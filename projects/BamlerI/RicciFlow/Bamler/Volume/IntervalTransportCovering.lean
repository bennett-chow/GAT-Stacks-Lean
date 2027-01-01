/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.IntervalPackingCardinal
import RicciFlow.Bamler.Transport.IntervalFiniteCover

/-!
# Covering transport neighborhoods on arbitrary time intervals

The actual Ricci geometry supplies the bound on every finite packing, using
a separate admitted closed restriction for each finite comparison.
Finite maximal packing then covers any original subset by transport balls
whose centers belong to that subset. The same dimensional coefficient
works for every scale up to the prescribed maximum scale.

Source: Bamler I, arXiv:2008.07093v3, Theorem 9.11 (`Thm_covering`,
`eq_thm_covering`). These are actual-Ricci variants. The broader printed
Section 9 super-Ricci scope and literal ambient conventions remain separate
source obligations; this file does not amend that source contract.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every subset of the actual transport neighborhood has a finite cover
with centers in that subset and the geometric cardinal bound. No packing,
volume, entropy, integrability or measurability hypothesis is supplied. -/
theorem exists_transportBallOn_cover
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p₀ : TimePoint M J) {r A Tminus Tplus Λ lam : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2 ∈ J)
    (hlam : 0 < lam) (hlammax : lam ≤ Λ) (hn : 0 < Module.finrank ℝ E)
    (X : Set (TimePoint M J))
    (hX : X ⊆ transportNeighborhoodOn g K hK hJ p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)) :
    ∃ F : Finset (TimePoint M J), (F : Set (TimePoint M J)) ⊆ X ∧
      Set.PairwiseDisjoint (F : Set (TimePoint M J))
        (fun p => transportBallOn g K hK hJ p (lam * r / 3)) ∧
      (F.card : ℝ) ≤
        transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ /
          lam ^ (Module.finrank ℝ E + 2) ∧
      X ⊆ ⋃ p ∈ F, transportBallOn g K hK hJ p (lam * r) := by
  have hSR (t : ℝ) (ht : t ∈ interior J) (x : M) (v : TangentSpace I x) :
      -2 * ricciTensor (g t) x v v ≤ deriv (fun u => (g u).inner x v v) t :=
    ((hflow.equation t (interior_subset ht) x v v).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).deriv.ge
  have hscale : (lam * r) ^ 2 ≤ Λ ^ 2 * r ^ 2 := by
    rw [mul_pow]
    gcongr
  have hthree : 3 * (lam * r / 3) = lam * r := by ring
  have hsource (p : TimePoint M J) (hp : p ∈ X) :
      p.2.1 - (3 * (lam * r / 3)) ^ 2 ∈ J := by
    obtain ⟨_, _, ht, _, _⟩ := hX hp
    rw [hthree]
    apply hJ.out hpast p.2.2
    exact ⟨by nlinarith only [ht, hscale], sub_le_self _ (sq_nonneg _)⟩
  have hcard (F : Finset (TimePoint M J)) (hFX : (F : Set (TimePoint M J)) ⊆ X)
      (hdis : Set.PairwiseDisjoint (F : Set (TimePoint M J))
        (fun p => transportBallOn g K hK hJ p (lam * r / 3))) :
      (F.card : ℝ) ≤
        transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ /
          lam ^ (Module.finrank ℝ E + 2) :=
    card_transportPackingOn_le hJ hflow hK p₀ hr hA hTm hTp hΛ hpast
      hlam hlammax hn F (hFX.trans hX) hdis
  obtain ⟨F, hFX, hFD, hbound, hcover⟩ :=
    exists_finset_transportBallOn_cover_of_card_le hJ hK hflow.metric_local_extension hSR X
      (by positivity : 0 < lam * r / 3) hsource hcard
  exact ⟨F, hFX, hFD, hbound, by simpa only [hthree] using hcover⟩

/-- The same actual finite cover with the printed real-power
normalization `lambda^(-n-2)`. -/
theorem exists_transportBallOn_cover_rpow
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p₀ : TimePoint M J) {r A Tminus Tplus Λ lam : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2 ∈ J)
    (hlam : 0 < lam) (hlammax : lam ≤ Λ) (hn : 0 < Module.finrank ℝ E)
    (X : Set (TimePoint M J))
    (hX : X ⊆ transportNeighborhoodOn g K hK hJ p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)) :
    ∃ F : Finset (TimePoint M J), (F : Set (TimePoint M J)) ⊆ X ∧
      (F.card : ℝ) ≤
        transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ *
          lam ^ (-(Module.finrank ℝ E : ℝ) - 2) ∧
      X ⊆ ⋃ p ∈ F, transportBallOn g K hK hJ p (lam * r) := by
  obtain ⟨F, hFX, _, hbound, hcover⟩ :=
    exists_transportBallOn_cover hJ hflow hK p₀ hr hA hTm hTp hΛ hpast
      hlam hlammax hn X hX
  refine ⟨F, hFX, ?_, hcover⟩
  have he : -(Module.finrank ℝ E : ℝ) - 2 = -((Module.finrank ℝ E + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  simpa only [he, Real.rpow_neg hlam.le, Real.rpow_natCast, div_eq_mul_inv] using hbound

end RicciFlow.Bamler.Volume
