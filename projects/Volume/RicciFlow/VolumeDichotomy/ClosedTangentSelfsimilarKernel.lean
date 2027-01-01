/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TangentClosedRescaling
import RicciFlow.Bamler.Structure.SelfsimilarScaling

/-! # Almost-selfsimilarity with the canonical kernel of a rescaled closed slab -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace N] in
/-- Almost-selfsimilarity on a different time domain with the same metric
uses only its genuine pole rows on the physical band and at the entropy anchor. -/
theorem closedTangent_selfsimilar_of_same_pole_rows {J J' : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J)
    (S' : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J') (hg : S'.base.metric = S.base.metric)
    {K K' : KernelFunction N} {T ε r : ℝ} {p : N} (hs : IsAlmostSelfsimilar S K T ε r p)
    (hd : Icc (splittingStart T ε r) T ⊆ J'.carrier)
    (hK : ∀ s ∈ Ico (splittingStart T ε r) T, ∀ y, K' p T y s = K p T y s) :
    IsAlmostSelfsimilar S' K' T ε r p := by
  let g := S.base.metric
  have band : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Ico (splittingStart T ε r) T :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt (splitting_time_order hs.epsilon_pos hs.epsilon_lt_one
      hs.radius_pos).2⟩
  have hbase : T - r ^ 2 ∈ Ico (splittingStart T ε r) T := by
    refine ⟨sub_le_sub_left ?_ T, sub_lt_self _ (sq_pos_of_pos hs.radius_pos)⟩
    exact le_mul_of_one_le_left (sq_nonneg r)
      ((one_le_inv₀ hs.epsilon_pos).mpr hs.epsilon_lt_one.le)
  have hp (s : ℝ) (hm : s ∈ Ico (splittingStart T ε r) T) :
      kernelPotential g K' s T p = kernelPotential g K s T p := by
    funext x
    simp only [kernelPotential, hK s hm]
  have hν (s : ℝ) (hm : s ∈ Ico (splittingStart T ε r) T) :
      conjugateKernelMeasure g K' T p s = conjugateKernelMeasure g K T p s := by
    simp only [conjugateKernelMeasure_of_lt _ _ hm.2, hK s hm]
  have hN : pointedNashEntropy g K' (T-r^2) T p = pointedNashEntropy g K (T-r^2) T p := by
    simp only [pointedNashEntropy, hK _ hbase]
  refine ⟨hs.epsilon_pos, hs.epsilon_lt_one, hs.radius_pos, hd, ?_, ?_, ?_⟩
  · change selfsimilarTensorError S'.base.metric K' T ε r p ≤ _
    rw [hg]
    refine le_trans ?_ hs.tensor_error
    change selfsimilarTensorError g K' T ε r p ≤ selfsimilarTensorError g K T ε r p
    apply le_of_eq
    unfold selfsimilarTensorError
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [hν t (band ht), hp t (band ht)]
  · intro t ht
    change selfsimilarScalarError S'.base.metric K' T r p t ≤ _
    rw [hg]
    refine le_trans ?_ (hs.scalar_error t ht)
    change selfsimilarScalarError g K' T r p t ≤ selfsimilarScalarError g K T r p t
    simp only [selfsimilarScalarError, hp t (band ht), hν t (band ht), hN, le_refl]
  · intro t ht x
    change _ ≤ metricScalarAt (S'.base.metric t) x
    rw [hg]
    exact hs.scalar_lower t ht x

/-- On an admissible normalized integer slab, uniqueness identifies every
strict-time row of its canonical kernel with the rescaled original kernel. -/
theorem closedTangent_rescaled_native_kernel_eq
    {a b : ℝ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (Icc a b)) (c : ℝ) (hc : 0 < c) (pole : ℝ) (n : ℕ)
    (hw : MapsTo (fun s : ℝ => pole + s/c) (closedPoleSlab n 0 (le_refl 0)).carrier (Icc a b))
    {s t : ℝ} (hs : s ∈ (closedPoleSlab n 0 (le_refl 0)).carrier)
    (ht : t ∈ (closedPoleSlab n 0 (le_refl 0)).carrier) (hst : s < t) (x y : N) :
    let G := rescaledMetricFamily g c hc pole
    let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hw
    heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth x t y s =
      rescaledKernel (Module.finrank ℝ E)
        (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) c pole x t y s := by
  intro G hG
  let φ := fun z : ℝ => pole + z/c
  have clock (z : ℝ) : c * (φ z-pole) = z := by dsimp [φ]; field_simp; ring
  have hst' : φ s < φ t := add_lt_add_right (div_lt_div_of_pos_right hst hc) pole
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (φ s) (hw hs) (φ t) (hw ht) hst'.le
  have hres := hK.rescaled hst' (hg.locallySmooth (φ s) (hw hs) (φ t) (hw ht) hst'.le) hc pole
  rw [clock,clock] at hres
  have hchosen := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth G ordConnected_Icc
    hG.locallySmooth s hs t ht hst.le
  exact hres.unique hchosen (show ((t,x),(s,y)) ∈ kernelDomain N s t from ⟨le_rfl,hst,le_rfl⟩)

end RicciFlow.VolumeDichotomy
