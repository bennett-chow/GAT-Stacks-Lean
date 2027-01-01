/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.PackingCardinal
import RicciFlow.Bamler.Transport.FiniteCover

/-!
# Covering arbitrary transport neighborhoods

The actual Ricci geometry supplies the bound on every finite packing.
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
theorem exists_transportBall_cover
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p₀ : SlabPoint M a b) {r A Tminus Tplus Λ lam : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : a ≤ p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2)
    (hlam : 0 < lam) (hlammax : lam ≤ Λ) (hn : 0 < Module.finrank ℝ E)
    (X : Set (SlabPoint M a b))
    (hX : X ⊆ transportNeighborhood S.family.metric K hK p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)) :
    ∃ F : Finset (SlabPoint M a b), (F : Set (SlabPoint M a b)) ⊆ X ∧
      Set.PairwiseDisjoint (F : Set (SlabPoint M a b))
        (fun p => transportBall S.family.metric K hK p (lam * r / 3)) ∧
      (F.card : ℝ) ≤
        transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ /
          lam ^ (Module.finrank ℝ E + 2) ∧
      X ⊆ ⋃ p ∈ F, transportBall S.family.metric K hK p (lam * r) := by
  have hSR (t : ℝ) (ht : t ∈ Ioo a b) (x : M) (v : TangentSpace I x) :
      -2 * ricciTensor (S.family.metric t) x v v ≤
        deriv (fun u => (S.family.metric u).inner x v v) t := by
    have hd := metricDerivAt S hS ⟨t, hflow ht⟩ x v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric t) x (vec2 v v)) t at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hd.deriv.ge
  have hscale : (lam * r) ^ 2 ≤ Λ ^ 2 * r ^ 2 := by
    rw [mul_pow]
    gcongr
  have hthree : 3 * (lam * r / 3) = lam * r := by ring
  have hsource (p : SlabPoint M a b) (hp : p ∈ X) :
      a ≤ p.2.1 - (3 * (lam * r / 3)) ^ 2 := by
    obtain ⟨_, _, ht, _, _⟩ := hX hp
    rw [hthree]
    nlinarith only [hpast, ht, hscale]
  have hcard (F : Finset (SlabPoint M a b)) (hFX : (F : Set (SlabPoint M a b)) ⊆ X)
      (hdis : Set.PairwiseDisjoint (F : Set (SlabPoint M a b))
        (fun p => transportBall S.family.metric K hK p (lam * r / 3))) :
      (F.card : ℝ) ≤
        transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ /
          lam ^ (Module.finrank ℝ E + 2) :=
    card_transportPacking_le S hS hK hg hflow hcarrier p₀ hr hA hTm hTp hΛ hpast
      hlam hlammax hn F (hFX.trans hX) hdis
  obtain ⟨F, hFX, hFD, hbound, hcover⟩ :=
    exists_finset_transportBall_cover_of_card_le hK hg hSR X
      (by positivity : 0 < lam * r / 3) hsource hcard
  exact ⟨F, hFX, hFD, hbound, by simpa only [hthree] using hcover⟩

/-- The same actual finite cover with the printed real-power
normalization `lambda^(-n-2)`. -/
theorem exists_transportBall_cover_rpow
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p₀ : SlabPoint M a b) {r A Tminus Tplus Λ lam : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : a ≤ p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2)
    (hlam : 0 < lam) (hlammax : lam ≤ Λ) (hn : 0 < Module.finrank ℝ E)
    (X : Set (SlabPoint M a b))
    (hX : X ⊆ transportNeighborhood S.family.metric K hK p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)) :
    ∃ F : Finset (SlabPoint M a b), (F : Set (SlabPoint M a b)) ⊆ X ∧
      (F.card : ℝ) ≤
        transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ *
          lam ^ (-(Module.finrank ℝ E : ℝ) - 2) ∧
      X ⊆ ⋃ p ∈ F, transportBall S.family.metric K hK p (lam * r) := by
  obtain ⟨F, hFX, _, hbound, hcover⟩ :=
    exists_transportBall_cover S hS hK hg hflow hcarrier p₀ hr hA hTm hTp hΛ hpast
      hlam hlammax hn X hX
  refine ⟨F, hFX, ?_, hcover⟩
  have he : -(Module.finrank ℝ E : ℝ) - 2 = -((Module.finrank ℝ E + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  simpa only [he, Real.rpow_neg hlam.le, Real.rpow_natCast, div_eq_mul_inv] using hbound

end RicciFlow.Bamler.Volume
