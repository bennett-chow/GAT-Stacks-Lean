/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudo
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Rows for `Lem_weak_bckwds_pseudo`: the pole `(pᵢ, Tᵢ)` as a closed unit source

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma `Lem_weak_bckwds_pseudo`
(lines 7165–7181). The frozen statement `LemWeakBckwdsPseudoStatement` has its pole at
`(p i, T i)` with `T i ≤ (X i).time` and only the backward window `[T i - D i, T i]`
regular. The cone-limit engine `SplitConeLimitStatementGen` takes rows whose pole is the
source's own `(time, basepoint)` and whose whole kernel slab is regular.

* `IsEvolvingHeatKernel.restrict_of_collar`: the SAME kernel restricts to a smaller slab
  `[c, d]` when the metric is locally smooth on a collar `[c', d]`, `c' < c`. Only the
  adjoint field changes: at `s ∈ [c, d)` both volume rates are the interior trace.
* `ClosedUnitRicciSource.weakBckwdsRow`: the same flow and kernel, pole `(p, T)`, kernel
  slab `[T - (D - 1), T]`.
* `EuclideanChartsConverge.comp`, `SplitCoordinatesConverge.comp`: hypothesis (v) passes
  to subsequences (any reindexing tending to infinity).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- At `s ∈ [c, d)` the volume rate of the slab `[c, d]` is that of any larger slab
`[a, b]`, given local smoothness on a collar `[c', d]` with `a ≤ c' < c`. -/
theorem volumeRateWithin_eq_of_collar
    {g : ℝ → SmoothRiemannianMetric I M} {a b c' c d s : ℝ}
    (hg : MetricFamilyLocallySmoothOn g c' d) (hac' : a ≤ c') (hc'c : c' < c)
    (hcd : c < d) (hdb : d ≤ b) (hs : s ∈ Ico c d) (x : M) :
    volumeRateWithin g c d s x = volumeRateWithin g a b s x := by
  rw [volumeRateWithin_restrict hg hc'c.le hcd le_rfl ⟨hs.1, hs.2.le⟩ x,
    volumeRateWithin_eq_half_traceTimeDerivMetric g ⟨hc'c.trans_le hs.1, hs.2⟩ x,
    volumeRateWithin_eq_half_traceTimeDerivMetric g
      ⟨hac'.trans_lt (hc'c.trans_le hs.1), hs.2.trans_le hdb⟩ x]

variable [I.Boundaryless]

/-- **Restriction of the same kernel to a smaller slab over a smooth collar.** As
`IsEvolvingHeatKernel.restrict`, with the local smoothness hypothesis only on `[c', d]`
for some `a ≤ c' < c`, instead of on the whole original slab `[a, b]`. -/
theorem IsEvolvingHeatKernel.restrict_of_collar
    {g : ℝ → SmoothRiemannianMetric I M} {a b c' c d : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g c' d)
    (hac' : a ≤ c') (hc'c : c' < c) (hcd : c < d) (hdb : d ≤ b) :
    IsEvolvingHeatKernel g c d K := by
  have hac : a ≤ c := hac'.trans hc'c.le
  have hsol : ∀ s ∈ Ico c d, ∀ φ : M → ℝ, Continuous φ →
      IsHeatSolution g s d φ (kernelEvolution g K s φ) := by
    intro s hs φ hφ
    exact (hK.solvesContinuousData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).restrict_terminal
      hdb
  refine ⟨hK.smooth.mono hac hdb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hcs hst htd
    exact hK.positive s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd x y
    exact (hK.forward s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc le_rfl hdb)
  · intro s t hcs hst htd x y
    rw [volumeRateWithin_eq_of_collar hg hac' hc'c hcd hdb ⟨hcs, hst.trans_le htd⟩ y]
    exact (hK.adjoint s t (hac.trans hcs) hst (htd.trans hdb) x y).mono
      (Icc_subset_Icc hac le_rfl)
  · intro s t hcs hst htd
    exact hK.integrableEarlier s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.integrableLater s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s t hcs hst htd
    exact hK.mass s t (hac.trans hcs) hst (htd.trans hdb)
  · intro s r t hcs hsr hrt htd
    exact hK.composition s r t (hac.trans hcs) hsr hrt (htd.trans hdb)
  · intro s hs φ hφ u hu
    exact ((isHeatSolution_iff_potential_zero g s d φ u).mp hu).unique
      ((isHeatSolution_iff_potential_zero g s d φ _).mp (hsol s hs φ hφ)) continuousOn_const
  · intro s hs φ hφ
    exact (hK.smoothPositiveTimeData s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Ioc_subset_Ioc le_rfl hdb) Subset.rfl)
  · intro s hs φ hφ U hU
    exact Filter.Eventually.filter_mono (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))
      (hK.uniformInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ U hU)
  · intro s hs φ hφ
    exact (hK.smoothInitial s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ φ hφ).mono
      (Set.prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  · intro t ht x φ hφ
    exact (hK.weakEarlier t ⟨hac.trans_lt ht.1, ht.2.trans hdb⟩ x φ hφ).mono_left
      (nhdsWithin_mono t (Ico_subset_Ico hac le_rfl))
  · intro s hs y φ hφ
    exact (hK.weakLater s ⟨hac.trans hs.1, hs.2.trans_le hdb⟩ y φ hφ).mono_left
      (nhdsWithin_mono s (Ioc_subset_Ioc le_rfl hdb))

end RicciFlow.Analysis.Heat.Evolving

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The same flow and kernel, with pole `(p, T)` and kernel slab `[T - (D - 1), T]`,
for a regular backward window `[T - D, T]` inside the supplied slab. -/
def ClosedUnitRicciSource.weakBckwdsRow (X : ClosedUnitRicciSource.{u} E) (p : X.data.M)
    (T D : ℝ) (hks : X.kernelStart ≤ T - D) (hD : 1 < D) (hT : T ≤ X.time)
    (hreg : Icc (T - D) T ⊆ X.domain.regular) : ClosedUnitRicciSource.{u} E where
  domain := X.domain
  data := { X.data with basepoint := p }
  compact := X.compact
  connected := X.connected
  interval := X.interval
  regular := X.regular
  kernel := X.kernel
  kernelStart := T - (D - 1)
  time := T
  isKernel := X.isKernel.restrict_of_collar
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg) hks
    (by linarith) (by linarith) hT

/-- Hypothesis (v), metric part, passes to reindexings tending to infinity. -/
theorem EuclideanChartsConverge.comp {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ}
    {T : ℕ → ℝ} {p : ∀ i, (X i).data.M} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : EuclideanChartsConverge X n T p U ψ) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    EuclideanChartsConverge (fun i => X (σ i)) n (fun i => T (σ i)) (fun i => p (σ i))
      (fun i => U (σ i)) (fun i => ψ (σ i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => h1 (σ i), fun K hK => hσ.eventually (h2 K hK), fun i => h3 (σ i),
    fun K hK m ε hε => hσ.eventually (h4 K hK m ε hε)⟩

/-- Hypothesis (v), splitting part, passes to reindexings tending to infinity. -/
theorem SplitCoordinatesConverge.comp {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ}
    {T : ℕ → ℝ} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    (h : SplitCoordinatesConverge X n T ψ y) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    SplitCoordinatesConverge (fun i => X (σ i)) n (fun i => T (σ i)) (fun i => ψ (σ i))
      (fun i => y (σ i)) :=
  fun K hK m ε hε => hσ.eventually (h K hK m ε hε)

end RicciFlow.Bamler.Structure
