/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AncientClosedHeatLimit
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScaling
import RicciFlow.VolumeDichotomy.TangentOrdinaryRescaling

/-! Rebase and rescale genuine closed Ricci flows at arbitrary actual poles.
The new native closed heat kernel is identified by uniqueness with the exact
parabolic rescaling of the old kernel. A uniform old all-times/all-poles Nash
bound therefore supplies a scale-independent new unit-scale Nash bound. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace N] [CompactSpace N] in
/-- Actual source Ricci equations on every admitted normalized closed slab,
with the precise affine old-time clock. -/
theorem closed_rescaled_ricciFlowOn
    {a b : ℝ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (Icc a b)) (c : ℝ) (hc : 0 < c) (pole : ℝ) (n : ℕ)
    (hwindow : MapsTo (fun s : ℝ => pole + s/c)
      (closedPoleSlab n 0 (le_refl 0)).carrier (Icc a b)) :
    IsRicciFlowOn (rescaledMetricFamily g c hc pole)
      (closedPoleSlab n 0 (le_refl 0)).carrier :=
  (tangent_isRicciFlowOn_parabolic hg c hc pole).mono hwindow

/-- Native closed-kernel entropy after genuine parabolic rescaling equals
that of the same original kernel at the exact two old times. -/
theorem closed_rescaled_kernel_nash_eq
    {a b : ℝ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (Icc a b)) (c : ℝ) (hc : 0 < c) (pole : ℝ) (n : ℕ)
    (hwindow : MapsTo (fun s : ℝ => pole + s/c)
      (closedPoleSlab n 0 (le_refl 0)).carrier (Icc a b))
    {s t : ℝ} (hs : s ∈ (closedPoleSlab n 0 (le_refl 0)).carrier)
    (ht : t ∈ (closedPoleSlab n 0 (le_refl 0)).carrier) (hst : s < t) (x : N) :
    let G := rescaledMetricFamily g c hc pole
    let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
    pointedNashEntropy G (heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth)
      s t x = pointedNashEntropy g
        (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
        (pole+s/c) (pole+t/c) x := by
  let G := rescaledMetricFamily g c hc pole
  let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
  let K := heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth
  let K' := heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth
  let φ := fun r : ℝ => pole+r/c
  have hφ (r : ℝ) : c*(φ r-pole) = r := by dsimp [φ]; field_simp; ring
  have hst' : φ s < φ t := add_lt_add_right (div_lt_div_of_pos_right hst hc) pole
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (φ s) (hwindow hs) (φ t) (hwindow ht) hst'.le
  have hres := hK.rescaled hst'
    (hg.locallySmooth (φ s) (hwindow hs) (φ t) (hwindow ht) hst'.le) hc pole
  rw [hφ,hφ] at hres
  have hchosen := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth G ordConnected_Icc
    hG.locallySmooth s hs t ht hst.le
  have he := hres.unique hchosen
  have hrow (y : N) : K' x t y s = rescaledKernel (Module.finrank ℝ E) K c pole x t y s :=
    he (show ((t,x),(s,y)) ∈ kernelDomain N s t from ⟨le_rfl,hst,le_rfl⟩)
  have hN := pointedNashEntropy_parabolic_rescale hK le_rfl hst' le_rfl c hc pole x
  rw [hφ,hφ] at hN
  change pointedNashEntropy G K' s t x = pointedNashEntropy g K (φ s) (φ t) x
  rw [← hN]
  simp only [pointedNashEntropy,hrow]
  rfl

/-- The original all-times/all-centers bound gives the exact unit-scale
entropy anchor of every admitted normalized closed source row. -/
theorem closed_rescaled_kernel_nash_unit_lower
    {a b L : ℝ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (Icc a b))
    (hN : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → ∀ x : N,
      L ≤ pointedNashEntropy g
        (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) s t x)
    (c : ℝ) (hc : 0 < c) (pole : ℝ) (n : ℕ)
    (hwindow : MapsTo (fun s : ℝ => pole + s/c)
      (closedPoleSlab n 0 (le_refl 0)).carrier (Icc a b)) (x : N) :
    let G := rescaledMetricFamily g c hc pole
    let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
    L ≤ pointedNashEntropy G
      (heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth) (-1) 0 x := by
  have hs : (-1 : ℝ) ∈ (closedPoleSlab n 0 (le_refl 0)).carrier := by
    change -((n : ℝ)+1) ≤ -1 ∧ -1 ≤ 0
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : (0 : ℝ) ∈ (closedPoleSlab n 0 (le_refl 0)).carrier := by
    change -((n : ℝ)+1) ≤ 0 ∧ 0 ≤ 0
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp only
  rw [closed_rescaled_kernel_nash_eq g hg c hc pole n hwindow hs ht (by norm_num)]
  exact hN _ (hwindow hs) _ (hwindow ht)
    (by
      have hd := div_lt_div_of_pos_right (by norm_num : (-1 : ℝ) < 0) hc
      dsimp only
      linarith) x

end RicciFlow.VolumeDichotomy
